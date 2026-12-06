import NativePatchedCallback

/-! The native typed traversal carries dual priority state online. Each
actual leaf builds its scoped cuts from the enclosing cells before
executing the physical transaction, with the same serial and probe order. -/

noncomputable section

namespace UndirectedSSSP.NativePatchedRun

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut Clock Slice)
open NativeSchedule (Plan Reading lowerCut)
open NativeCalendarCoverage (View)
open NativeCutPatches (Path Width Index)
open NativePatchedCallback (State Setup Good)
open NativePhysicalCalendar (Addressing)
open PhysicalBusiness (GraphRows)
open ProxyCalendar (Fire)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {n : Nat}
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}
variable {full tree : MarkTree.Tree ℝ}

structure Frame (full tree : MarkTree.Tree ℝ) where
  view : View full tree
  wrap : Path tree → Path full
  site_exact : ∀ p, (wrap p).site = view.embed p.site
  cuts_exact : ∀ p, (wrap p).cuts = view.cuts p.cuts

def Frame.origin (tree : MarkTree.Tree ℝ) : Frame tree tree :=
  ⟨View.identity tree,id,fun _ => rfl,fun _ => rfl⟩

def Frame.left {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (frame : Frame full (.join l cell.width r)) : Frame full l :=
  ⟨frame.view.left,fun p => frame.wrap (.left cell lw rw p),
    fun p => frame.site_exact (.left cell lw rw p),
    fun p => frame.cuts_exact (.left cell lw rw p)⟩

def Frame.right {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (frame : Frame full (.join l cell.width r)) : Frame full r :=
  ⟨frame.view.right,fun p => frame.wrap (.right cell lw rw p),
    fun p => frame.site_exact (.right cell lw rw p),
    fun p => frame.cuts_exact (.right cell lw rw p)⟩

def Frame.uniform (frame : Frame full tree) (cut : Cut ℝ) : Site full → Cut ℝ :=
  frame.view.cuts (fun _ => cut)

theorem Frame.uniform_mono (frame : Frame full tree) {a b : Cut ℝ} (ordered : a.Included b) :
    ∀ s, (frame.uniform a s).Included (frame.uniform b s) := by
  intro s
  rcases frame.view.split s with ⟨inside,rfl⟩ | ⟨outside,fixed⟩
  · simpa only [Frame.uniform,frame.view.inside] using ordered
  · rw [Frame.uniform,Frame.uniform,fixed,fixed]
    exact Cut.inc_refl _

private theorem Frame.left_lower {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (frame : Frame full (.join l cell.width r)) :
    (frame.left cell lw rw).uniform (lowerCut cell.lower) = frame.uniform (lowerCut cell.lower) := by
  apply congrArg frame.view.cuts
  funext s
  cases s <;> rfl

private theorem Frame.right_lower {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (frame : Frame full (.join l cell.width r)) :
    (frame.right cell lw rw).uniform (lowerCut cell.lower) = (frame.left cell lw rw).uniform cell.rightCut := by
  apply congrArg frame.view.cuts
  funext s
  cases s <;> rfl

private theorem Frame.right_upper {l r : MarkTree.Tree ℝ} (cell : Slice ℝ) (lw : Width l) (rw : Width r)
    (frame : Frame full (.join l cell.width r)) :
    (frame.right cell lw rw).uniform cell.rightCut = frame.uniform cell.rightCut := by
  apply congrArg frame.view.cuts
  funext s
  cases s <;> rfl

def Ready {loc : Addressing A T full} {rows : GraphRows g point}
    (cfg : Setup loc rows n) (compare : DecidableLE ℝ) (s : State A T full n) : Prop :=
  (∀ fire, Good cfg compare s.cuts fire s.dual) ∧
    s.dual.raw.store.view cfg.addr = s.control.book.physical.bank

variable {loc : Addressing A T full} {rows : GraphRows g point}

def run {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r) (compare : DecidableLE ℝ) :
    {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
      Plan (NativePhysicalCalendar.State A T full) tree lo hi → Index tree → Frame full tree
      → Nat → State A T full n → State A T full n × List (Reading tree)
  | _,_,_,.skip _,_,_,_,state => (state,[])
  | _,_,_,.choose _ branch,idx,frame,serial,state => run cfg dispatch compare (branch state.control) idx frame serial state
  | _,lo,hi,.leaf m _ _,_,frame,serial,state => by
    classical
    let leaf := frame.view.embed (.vertex m)
    exact match loc.handle leaf with
    | none => (state,[])
    | some handle =>
      if state.control.machine.finished handle then (state,[]) else
        let fire := ClosedPhysicalRoot.event loc.ports handle (state.control.machine.key handle) state.control.book.next
        if NativeSchedule.Contains lo hi fire.key then
          let issued := {fire with serial := serial}
          let path := frame.wrap (.leaf m hi)
          (NativePatchedCallback.act cfg dispatch compare path handle issued state,
            [⟨issued,.vertex m,fun _ => hi⟩])
        else (state,[])
  | _,_,_,.cell j left right,.node lw rw li ri,frame,serial,state =>
    let first := run cfg dispatch compare left li (frame.left j lw rw) serial state
    let later := run cfg dispatch compare right ri (frame.right j lw rw) (serial+first.2.length) first.1
    (later.1,first.2.map (NativeSchedule.fromLeft j) ++ later.2.map (NativeSchedule.fromRight j))
  | _,_,_,.within _ child _,idx,frame,serial,state => run cfg dispatch compare child idx frame serial state
  | _,_,_,.next first _ later,idx,frame,serial,state =>
    let before := run cfg dispatch compare first idx frame serial state
    let after := run cfg dispatch compare later idx frame (serial+before.2.length) before.1
    (after.1,before.2++after.2)

theorem run_exact {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r) (compare : DecidableLE ℝ)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (NativePhysicalCalendar.State A T full) tree lo hi)
    (idx : Index tree) (frame : Frame full tree) (serial : Nat) (state : State A T full n)
    (valid : Ready cfg compare state)
    (starts : ∀ s, (state.cuts s).Included (frame.uniform (lowerCut lo) s)) :
    let actual := run cfg dispatch compare plan idx frame serial state
    (actual.1.control,actual.2) =
      NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan frame.view.embed frame.view.cuts) serial state.control ∧
    Ready cfg compare actual.1 ∧ ∀ s, (actual.1.cuts s).Included (frame.uniform hi s) := by
  classical
  induction plan generalizing serial state with
  | skip bounds =>
    exact ⟨rfl,valid,fun s => (starts s).inc_trans (frame.uniform_mono bounds s)⟩
  | choose bounds branch ih => exact ih state.control idx frame serial state valid starts
  | @leaf m lo hi bounds template =>
    let leaf := frame.view.embed (.vertex m)
    let path := frame.wrap (.leaf m hi)
    have siteEq : path.site = leaf := frame.site_exact _
    have cutsEq : path.cuts = frame.uniform hi := frame.cuts_exact _
    have idleBound : ∀ s, (state.cuts s).Included (frame.uniform hi s) :=
      fun s => (starts s).inc_trans (frame.uniform_mono bounds s)
    cases registered : loc.handle leaf with
    | none =>
      simpa [run,NativePhysicalCalendar.decorate,NativeSchedule.run,← show leaf=frame.view.embed (.vertex m) from rfl,
        registered] using
        (show (state.control,([] : List (Reading (.vertex m))))=(state.control,[]) ∧
          Ready cfg compare state ∧ ∀ s, (state.cuts s).Included (frame.uniform hi s) from ⟨rfl,valid,idleBound⟩)
    | some handle =>
      by_cases already : state.control.machine.finished handle=true
      · simpa [run,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
          ← show leaf=frame.view.embed (.vertex m) from rfl,registered,already] using
          (show (state.control,([] : List (Reading (.vertex m))))=(state.control,[]) ∧
            Ready cfg compare state ∧ ∀ s, (state.cuts s).Included (frame.uniform hi s) from ⟨rfl,valid,idleBound⟩)
      · let fire := ClosedPhysicalRoot.event loc.ports handle (state.control.machine.key handle) state.control.book.next
        by_cases within : NativeSchedule.Contains lo hi fire.key
        · let issued := {fire with serial := serial}
          have chronological : ∀ s, (state.cuts s).Included (path.cuts s) := cutsEq.symm ▸ idleBound
          have preserved := NativePatchedCallback.act_exact cfg dispatch compare path handle issued state
            (valid.1 issued) valid.2 (path.patch_advances state.cuts chronological)
          have safe : Ready cfg compare (NativePatchedCallback.act cfg dispatch compare path handle issued state) :=
            ⟨fun _ => preserved.2.1,preserved.2.2⟩
          have endAt : ∀ s, ((NativePatchedCallback.act cfg dispatch compare path handle issued state).cuts s).Included
              (frame.uniform hi s) := by
            intro s
            change (path.cuts s).Included _
            rw [cutsEq]
            exact Cut.inc_refl _
          have equality : (NativePatchedCallback.act cfg dispatch compare path handle issued state).control =
              NativePhysicalCalendar.act loc rows leaf handle (frame.uniform hi) issued state.control := by
            simpa only [siteEq,cutsEq] using preserved.1
          simp only [run,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
            ← show leaf=frame.view.embed (.vertex m) from rfl,registered,already,Bool.false_eq_true,ite_false,
            ← show fire=ClosedPhysicalRoot.event loc.ports handle (state.control.machine.key handle) state.control.book.next from rfl,
            within,ite_true]
          let reading : Reading (.vertex m) := ⟨issued,.vertex m,fun _ => hi⟩
          exact ⟨congrArg (fun control => (control,[reading])) equality,safe,endAt⟩
        · simpa [run,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
            ← show leaf=frame.view.embed (.vertex m) from rfl,registered,already,
            ← show fire=ClosedPhysicalRoot.event loc.ports handle (state.control.machine.key handle) state.control.book.next from rfl,
            within] using
            (show (state.control,([] : List (Reading (.vertex m))))=(state.control,[]) ∧
              Ready cfg compare state ∧ ∀ s, (state.cuts s).Included (frame.uniform hi s) from ⟨rfl,valid,idleBound⟩)
  | @cell l r j left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let early := run cfg dispatch compare left li (frame.left j lw rw) serial state
      have earlyBound : ∀ s, (state.cuts s).Included ((frame.left j lw rw).uniform (lowerCut j.lower) s) := by
        rw [frame.left_lower j lw rw]
        exact starts
      obtain ⟨projectEarly,goodEarly,endEarly⟩ := il li (frame.left j lw rw) serial state valid earlyBound
      have laterBound : ∀ s, (early.1.cuts s).Included ((frame.right j lw rw).uniform (lowerCut j.lower) s) := by
        rw [frame.right_lower j lw rw]
        exact endEarly
      obtain ⟨projectLater,goodLater,endLater⟩ :=
        ir ri (frame.right j lw rw) (serial+early.2.length) early.1 goodEarly laterBound
      refine ⟨?_,goodLater,?_⟩
      · let late := run cfg dispatch compare right ri (frame.right j lw rw) (serial+early.2.length) early.1
        let originalEarly := NativeSchedule.run
          (NativePhysicalCalendar.decorate loc rows left (frame.left j lw rw).view.embed (frame.left j lw rw).view.cuts)
          serial state.control
        let originalLate := NativeSchedule.run
          (NativePhysicalCalendar.decorate loc rows right (frame.right j lw rw).view.embed (frame.right j lw rw).view.cuts)
          (serial+originalEarly.2.length) originalEarly.1
        have first : (early.1.control,early.2) = originalEarly := projectEarly
        have last : (late.1.control,late.2) = originalLate := by
          dsimp only [originalLate]
          rw [← first]
          exact projectLater
        change (late.1.control,early.2.map (NativeSchedule.fromLeft j) ++ late.2.map (NativeSchedule.fromRight j)) =
          (originalLate.1,originalEarly.2.map (NativeSchedule.fromLeft j) ++ originalLate.2.map (NativeSchedule.fromRight j))
        rw [← first,← last]
      · rw [← frame.right_upper j lw rw]
        exact endLater
  | within low child high ih =>
    have entry := fun s => (starts s).inc_trans (frame.uniform_mono low s)
    obtain ⟨project,good,upper⟩ := ih idx frame serial state valid entry
    exact ⟨project,good,fun s => (upper s).inc_trans (frame.uniform_mono high s)⟩
  | next before sep after ib ia =>
    let early := run cfg dispatch compare before idx frame serial state
    obtain ⟨projectEarly,goodEarly,endEarly⟩ := ib idx frame serial state valid starts
    have entry := fun s => (endEarly s).inc_trans (frame.uniform_mono sep s)
    obtain ⟨projectLater,goodLater,endLater⟩ := ia idx frame (serial+early.2.length) early.1 goodEarly entry
    refine ⟨?_,goodLater,endLater⟩
    simp only [run,NativePhysicalCalendar.decorate,NativeSchedule.run]
    rw [← projectEarly,← projectLater]


/-- The root uses a retained finite physical store on entry. Only this
root's priority views and static path-count index are initialized. -/
def start (cfg : Setup loc rows n) (compare : DecidableLE ℝ)
    (state : NativePhysicalCalendar.State A T full) (openAt : ℝ)
    (store : IndexedPassiveRetirement.Storage n ℝ≥0) : State A T full n :=
  let cuts := fun _ : Site full => lowerCut openAt
  let fire : Fire := ⟨0,0,loc.ports.root,0,0,.hard,openAt⟩
  ⟨state,cuts,NativePendingPriority.Dual.initial compare cfg.addr cfg.raw cfg.tags.order loc.ports
    (NativePhysicalCalendar.cutsFor loc cuts) fire store⟩

omit [DecidableEq A] [DecidableEq T] in
theorem start_ready (cfg : Setup loc rows n) (compare : DecidableLE ℝ)
    (state : NativePhysicalCalendar.State A T full) (openAt : ℝ)
    (store : IndexedPassiveRetirement.Storage n ℝ≥0)
    (bank : store.view cfg.addr = state.book.physical.bank) :
    Ready cfg compare (start cfg compare state openAt store) :=
  ⟨fun fire => NativePendingPriority.Dual.initial_good compare cfg.addr cfg.raw cfg.tags.order loc.ports _ fire store,
    bank⟩

def execute {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r) (compare : DecidableLE ℝ)
    (layout : NativeSchedule.Layout (NativePhysicalCalendar.State A T full) full)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (state : NativePhysicalCalendar.State A T full) (store : IndexedPassiveRetirement.Storage n ℝ≥0) :
    State A T full n × List (Reading full) :=
  let plan := NativeSchedule.compile layout lo hi bounds
  run cfg dispatch compare plan (NativeCutPatches.index full) (Frame.origin full) state.book.next
    (start cfg compare state lo store)

theorem execute_exact {a r : Nat} (cfg : Setup loc rows n)
    (dispatch : IndexedNativeCalendar.Dispatch loc.ports rows a r) (compare : DecidableLE ℝ)
    (layout : NativeSchedule.Layout (NativePhysicalCalendar.State A T full) full)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi)
    (state : NativePhysicalCalendar.State A T full) (store : IndexedPassiveRetirement.Storage n ℝ≥0)
    (bank : store.view cfg.addr = state.book.physical.bank) :
    let result := execute cfg dispatch compare layout lo hi bounds state store
    (result.1.control,result.2) = NativePhysicalCalendar.run loc rows layout lo hi bounds state ∧
      Ready cfg compare result.1 ∧ ∀ s, (result.1.cuts s).Included hi :=
  run_exact cfg dispatch compare (NativeSchedule.compile layout lo hi bounds)
    (NativeCutPatches.index full) (Frame.origin full) state.book.next (start cfg compare state lo store)
    (start_ready cfg compare state lo store bank) (fun _ => Cut.inc_refl _)

end UndirectedSSSP.NativePatchedRun
