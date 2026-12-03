import NativeRootForest

/-! Consecutive tagged cells cover all installed handles even when the
actual physical callbacks decrease other keys. The inherited cut at every
receiver pays its already swept prefix. -/

noncomputable section

namespace UndirectedSSSP.NativeCalendarCoverage

open scoped NNReal
open MarkTree (Site)
open NativeCuts (Cut Clock Slice)
open NativeSchedule (Plan Reading lowerCut)
open NativePhysicalCalendar (Addressing State)
open PhysicalBusiness (GraphRows)
open WindowExhaustion (Machine Offer)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def Installed {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (a : A) : Prop :=
  loc.handle (loc.address a) = some a

def KeyInterval {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree)
    (lower : Site tree → Cut ℝ) (cap : ℝ) (state : State A T tree) : Prop :=
  ∀ a, Installed loc a → state.machine.finished a = false →
    (lower (loc.address a)).endpoint ≤ state.machine.key a ∧ state.machine.key a ≤ cap

private theorem proposals_have_cut {c : ProxyCalendar.Fire} (rows : GraphRows g point)
    (snapshot : PhysicalBusiness.Body T) (cuts : ProxyCalendar.Fire → Cut ℝ) :
    ∀ p ∈ (rows.deliver c cuts snapshot).2, p.frontier = cuts p.target := by
  have sendRows {x : T} (rs : List (PhysicalBusiness.Row g point x)) (z : ℝ≥0)
      (acc : PhysicalBusiness.Body T × List ScalarExecution.Proposal)
      (good : ∀ p ∈ acc.2, p.frontier = cuts p.target) :
      ∀ p ∈ (rs.foldl (fun a r => PhysicalBusiness.row z cuts r a) acc).2,
        p.frontier = cuts p.target := by
    induction rs generalizing acc with
    | nil => exact good
    | cons r rs ih =>
      apply ih
      cases r with
      | physical => exact good
      | scalar | hostWake =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | rest
        · rfl
        · exact good _ rest
  have all (batches : List (PhysicalBusiness.Batch g point))
      (acc : PhysicalBusiness.Body T × List ScalarExecution.Proposal)
      (good : ∀ p ∈ acc.2, p.frontier = cuts p.target) :
      ∀ p ∈ (batches.foldl (PhysicalBusiness.send c snapshot cuts) acc).2,
        p.frontier = cuts p.target := by
    induction batches generalizing acc with
    | nil => exact good
    | cons b more ih =>
      apply ih
      unfold PhysicalBusiness.send
      cases found : PhysicalBusiness.source b c snapshot acc.1 with
      | none => exact good
      | some bought =>
        obtain ⟨z,flags⟩ := bought
        exact sendRows b.rows z _ good
  exact all rows.batches (snapshot,[]) (fun _ h => by contradiction)

omit [DecidableEq A] in
private theorem committed_floors {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (rows : GraphRows g point)
    (a : A) (key : ℝ) (cuts : Site tree → Cut ℝ) (book : ClosedPhysicalRoot.Book A T) :
    ∀ o ∈ (ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts)
      a key book).2, o.nativeFloor = (cuts (loc.address o.destination)).endpoint := by
  intro o member
  obtain ⟨p,kept,rfl⟩ := List.mem_map.mp member
  have hit := proposals_have_cut rows _ _ p (List.mem_filter.mp kept).1
  exact congrArg Cut.endpoint hit

private theorem update_bounds {B : Type*} (low : A → ℝ) (cap : ℝ)
    (registered : A → Prop) (os : List (Offer A)) (m : Machine A B)
    (safe : ∀ a, registered a → m.finished a = false → low a ≤ m.key a ∧ m.key a ≤ cap)
    (paid : ∀ o ∈ os, low o.destination ≤ o.nativeFloor) :
    (∀ a, registered a → (os.foldl WindowExhaustion.update m).finished a = false →
      low a ≤ (os.foldl WindowExhaustion.update m).key a ∧ (os.foldl WindowExhaustion.update m).key a ≤ cap) ∧
    (os.foldl WindowExhaustion.update m).finished = m.finished := by
  induction os generalizing m with
  | nil => exact ⟨safe,rfl⟩
  | cons o os ih =>
    have good : ∀ a, registered a → (WindowExhaustion.update m o).finished a = false →
        low a ≤ (WindowExhaustion.update m o).key a ∧ (WindowExhaustion.update m o).key a ≤ cap := by
      intro a reg live
      have prior := safe a reg live
      by_cases same : a = o.destination
      · subst a
        have floor := paid o List.mem_cons_self
        simp only [WindowExhaustion.update,ite_true]
        exact ⟨le_min prior.1 (floor.trans ((le_max_left ..).trans (le_max_right ..))),
          (min_le_left _ _).trans prior.2⟩
      · simpa [WindowExhaustion.update,same] using prior
    exact ih (WindowExhaustion.update m o) good (fun p hp => paid p (List.mem_cons_of_mem _ hp))

private theorem act_keys {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (leaf : Site tree) (handle : A) (previous cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire)
    (cap : ℝ) (s : State A T tree) (prior : KeyInterval loc previous cap s)
    (later : ∀ i, (previous i).endpoint ≤ (cuts i).endpoint) :
    let next := NativePhysicalCalendar.act loc rows leaf handle cuts fire s
    KeyInterval loc previous cap next ∧ next.machine.finished handle = true ∧
      (∀ a, s.machine.finished a = true → next.machine.finished a = true) := by
  let res := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) handle fire.key s.book
  let updated := {s.machine with body := res.1, finished := fun a => a == handle || s.machine.finished a}
  have bounds : ∀ a, Installed loc a → updated.finished a = false →
      (previous (loc.address a)).endpoint ≤ updated.key a ∧ updated.key a ≤ cap := by
    intro a reg alive
    exact prior a reg (Bool.or_eq_false_iff.mp alive).2
  have paid (o : Offer A) (ho : o∈res.2) : (previous (loc.address o.destination)).endpoint ≤ o.nativeFloor :=
    (later _).trans_eq (committed_floors loc rows handle fire.key cuts s.book o ho).symm
  obtain ⟨safe,same⟩ := update_bounds (fun a => (previous (loc.address a)).endpoint)
    cap (Installed loc) res.2 updated bounds paid
  change (∀ a, Installed loc a → (res.2.foldl WindowExhaustion.update updated).finished a = false →
      (previous (loc.address a)).endpoint ≤ (res.2.foldl WindowExhaustion.update updated).key a ∧
      (res.2.foldl WindowExhaustion.update updated).key a ≤ cap) ∧
    (res.2.foldl WindowExhaustion.update updated).finished handle = true ∧
    ∀ a, s.machine.finished a = true → (res.2.foldl WindowExhaustion.update updated).finished a = true
  rw [same]
  rw [same] at safe
  exact ⟨safe,by simp [updated],fun a h => by simp [updated,h]⟩

/-- The inherited view either reads the matching site in the active subtree
or holds a fixed frontier previous another child. -/
structure View (full tree : MarkTree.Tree ℝ) where
  embed : Site tree → Site full
  cuts : (Site tree → Cut ℝ) → Site full → Cut ℝ
  inside : ∀ site reads, cuts reads (embed site) = reads site
  split : ∀ site, (∃ sub, embed sub = site) ∨ ∃ fixed, ∀ reads, cuts reads site = fixed

def View.identity (tree : MarkTree.Tree ℝ) : View tree tree :=
  ⟨id,id,fun _ _ => rfl,fun site => .inl ⟨site,rfl⟩⟩

def View.left {full l r : MarkTree.Tree ℝ} {cell : Slice ℝ}
    (outer : View full (.join l cell.width r)) : View full l where
  embed := outer.embed ∘ Site.left
  cuts := fun reads => outer.cuts (PhysicalBusiness.leftView cell reads)
  inside := fun site reads => outer.inside (.left site) _
  split := by
    intro v
    rcases outer.split v with ⟨part,rfl⟩ | ⟨c,exactCut⟩
    · cases part with
      | left x => exact .inl ⟨x,rfl⟩
      | right x => exact .inr ⟨lowerCut cell.lower,fun _ => outer.inside (.right x) _⟩
    · exact .inr ⟨c,fun _ => exactCut _⟩

def View.right {full l r : MarkTree.Tree ℝ} {cell : Slice ℝ}
    (outer : View full (.join l cell.width r)) : View full r where
  embed := outer.embed ∘ Site.right
  cuts := fun reads => outer.cuts (PhysicalBusiness.rightView cell reads)
  inside := fun site reads => outer.inside (.right site) _
  split := by
    intro v
    rcases outer.split v with ⟨part,rfl⟩ | ⟨c,exactCut⟩
    · cases part with
      | left x => exact .inr ⟨cell.rightCut,fun _ => outer.inside (.left x) _⟩
      | right x => exact .inl ⟨x,rfl⟩
    · exact .inr ⟨c,fun _ => exactCut _⟩

theorem View.mono {full tree : MarkTree.Tree ℝ} (view : View full tree)
    (previous into : Site tree → Cut ℝ) (older : ∀ i, (previous i).endpoint ≤ (into i).endpoint) :
    ∀ i, (view.cuts previous i).endpoint ≤ (view.cuts into i).endpoint := by
  intro i
  rcases view.split i with ⟨sub,rfl⟩ | ⟨c,fixed⟩
  · rw [view.inside,view.inside]
    exact older sub
  · rw [fixed previous,fixed into]

/-- Complete visits use the native `cell` cuts and adjoining open
subintervals. In particular a final singleton includes equality at its cap. -/
inductive Sweep (σ : Type*) : {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ tree lo hi → Prop where
  | empty {tree lo} (bounds : (lowerCut lo).Included (lowerCut lo)) :
      @Sweep σ tree lo (lowerCut lo) (Plan.skip bounds)
  | same {tree lo hi} {plan : Plan σ tree lo hi}
      (left : (lowerCut lo).Included (lowerCut lo)) (right : hi.Included hi)
      (visits : @Sweep σ _ _ _ plan) : @Sweep σ _ _ _ (Plan.within left plan right)
  | leaf (m : Bool) {lo hi} (bounds : (lowerCut lo).Included hi) (action : NativeSchedule.Action σ) :
      @Sweep σ _ _ _ (Plan.leaf m bounds action)
  | cell {l r} (j : Slice ℝ) {left : Plan σ l j.lower j.rightCut} {right : Plan σ r j.lower j.rightCut}
      (first : @Sweep σ _ _ _ left) (second : @Sweep σ _ _ _ right) :
      @Sweep σ _ _ _ (Plan.cell j left right)
  | next {tree lo mid hi} {first : Plan σ tree lo (lowerCut mid)} {later : Plan σ tree mid hi}
      (a : @Sweep σ _ _ _ first) (b : @Sweep σ _ _ _ later) :
      @Sweep σ _ _ _ (Plan.next first (fun _ h => h) later)
  | choose {tree lo hi} (bounds : (lowerCut lo).Included hi) (p : σ → Plan σ tree lo hi)
      (covers : ∀ s, @Sweep σ _ _ _ (p s)) : @Sweep σ _ _ _ (Plan.choose bounds p)

theorem Sweep.endpoint {σ : Type*} {tree lo hi} {plan : Plan σ tree lo hi} (_covers : Sweep σ plan) :
    lo ≤ hi.endpoint := by
  have h := NativeSchedule.Plan.bounds plan
  by_contra! gap
  let z := (lo+hi.endpoint)/2
  have high : hi.endpoint < z := by dsimp [z]; linarith
  have low : z < lo := by dsimp [z]; linarith
  have inside := h (show (lowerCut lo).Admits z from not_le.mpr low)
  cases closed : hi.closed
  · have stays : ¬hi.endpoint ≤ z := by simpa [Cut.Admits,closed] using inside
    exact stays high.le
  · have stays : z ≤ hi.endpoint := by simpa [Cut.Admits,closed] using inside
    exact (not_le_of_gt high) stays

private theorem View.left_start {full l r : MarkTree.Tree ℝ} {cell : Slice ℝ}
    (view : View full (.join l cell.width r)) :
    (view.left (cell := cell)).cuts (fun _ => lowerCut cell.lower) = view.cuts (fun _ => lowerCut cell.lower) := by
  change view.cuts (PhysicalBusiness.leftView cell _) = view.cuts _
  apply congrArg view.cuts
  funext site
  cases site <;> rfl

private theorem View.right_start {full l r : MarkTree.Tree ℝ} {cell : Slice ℝ}
    (view : View full (.join l cell.width r)) :
    (view.right (cell := cell)).cuts (fun _ => lowerCut cell.lower) =
      (view.left (cell := cell)).cuts (fun _ => cell.rightCut) := by
  change view.cuts (PhysicalBusiness.rightView cell _) = view.cuts (PhysicalBusiness.leftView cell _)
  apply congrArg view.cuts
  funext site
  cases site <;> rfl

private theorem View.right_end {full l r : MarkTree.Tree ℝ} {cell : Slice ℝ}
    (view : View full (.join l cell.width r)) :
    (view.right (cell := cell)).cuts (fun _ => cell.rightCut) = view.cuts (fun _ => cell.rightCut) := by
  change view.cuts (PhysicalBusiness.rightView cell _) = view.cuts _
  apply congrArg view.cuts
  funext site
  cases site <;> rfl

omit [DecidableEq A] [DecidableEq T] in
private theorem View.constant_at_other {full : MarkTree.Tree ℝ} {mark : Bool}
    (view : View full (.vertex mark)) {loc : Addressing A T full}
    (a : A) (registered : Installed loc a) (other : loc.handle (view.embed (.vertex mark)) ≠ some a)
    (first last : Cut ℝ) :
    view.cuts (fun _ => first) (loc.address a) = view.cuts (fun _ => last) (loc.address a) := by
  rcases view.split (loc.address a) with ⟨site,eq⟩ | ⟨fixed,same⟩
  · cases site
    exact False.elim (other (eq ▸ installedAt registered))
  · rw [same,same]
where
  installedAt (known : Installed loc a) : loc.handle (loc.address a) = some a := known

/-- All registered keys retain the exposed frontier and permanent cap.
At the cap, every installed handle really fires and remains retired. -/
theorem Sweep.execute {full tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (loc : Addressing A T full) (rows : GraphRows g point)
    (inverse : ∀ site a, loc.handle site = some a → loc.address a = site)
    {plan : Plan (State A T full) tree lo hi} (sweep : Sweep (State A T full) plan)
    (view : View full tree) (serial : Nat) (state : State A T full) (cap : ℝ)
    (inFrame : KeyInterval loc (view.cuts (fun _ => lowerCut lo)) cap state) :
    let result := (NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan view.embed view.cuts)
      serial state).1
    KeyInterval loc (view.cuts (fun _ => hi)) cap result ∧
      (∀ a, state.machine.finished a = true → result.machine.finished a = true) ∧
      (hi.Admits cap → ∀ site a, loc.handle (view.embed site) = some a → result.machine.finished a = true) := by
  classical
  induction sweep generalizing state serial with
  | @empty tree lo bounds =>
    exact ⟨inFrame,fun _ h => h,by
      intro terminal site a assigned
      cases h : state.machine.finished a
      · have address := inverse _ _ assigned
        have reg : Installed loc a := by unfold Installed; rw [address,assigned]
        have interval := inFrame a reg h
        have enters : view.cuts (fun _ => lowerCut lo) (loc.address a) = lowerCut lo := by
          rw [address,view.inside]
        rw [enters] at interval
        exact False.elim (terminal (interval.1.trans interval.2))
      · exact h⟩
  | @same tree lo hi plan left right ready ih => exact ih view serial state inFrame
  | @leaf m lo hi bounds template =>
    let site := view.embed (.vertex m)
    let cuts := view.cuts (fun _ => hi)
    let previous := view.cuts (fun _ => lowerCut lo)
    have increase : ∀ i, (previous i).endpoint ≤ (cuts i).endpoint :=
      view.mono _ _ (fun _ => (Sweep.leaf m bounds template).endpoint)
    cases install : loc.handle site with
    | none =>
      have safe : KeyInterval loc cuts cap state := by
        intro a installed live
        have same := view.constant_at_other a installed (by simp [site,install]) (lowerCut lo) hi
        simpa only [cuts,← same] using inFrame a installed live
      have absent : ∀ p a, loc.handle (view.embed p) = some a → state.machine.finished a = true := by
        intro p a there
        cases p
        simp [site,install] at there
      have empty : loc.handle (view.embed (.vertex m)) = none := install
      simpa only [NativePhysicalCalendar.decorate,empty,NativeSchedule.run] using
        And.intro safe (And.intro (fun (a : A) (h : state.machine.finished a = true) => h) (fun (_ : hi.Admits cap) => absent))
    | some handle =>
      have placed : loc.address handle = site := inverse site handle install
      have owns : Installed loc handle := by unfold Installed; rw [placed,install]
      have leafFloor : previous (loc.address handle) = lowerCut lo := by
        rw [placed]
        exact view.inside (.vertex m) _
      have decorated : NativePhysicalCalendar.decorate loc rows (.leaf m bounds template) view.embed view.cuts =
          .leaf m bounds (NativePhysicalCalendar.leafAction loc rows site handle cuts) := by
        change loc.handle (view.embed (.vertex m)) = some handle at install
        simp only [NativePhysicalCalendar.decorate,install,site,cuts]
      have other (a : A) (ownsA : Installed loc a) (different : a ≠ handle) :
          previous (loc.address a) = cuts (loc.address a) :=
        view.constant_at_other a ownsA (by simpa [site,install,eq_comm] using different) (lowerCut lo) hi
      have rest (u : State A T full) (now : u.machine.finished handle = true)
          (has : KeyInterval loc previous cap u) : KeyInterval loc cuts cap u := by
        intro a reg live
        by_cases same : a = handle
        · subst a
          rw [now] at live
          contradiction
        · exact (other a reg same) ▸ has a reg live
      have complete (u : State A T full) (now : u.machine.finished handle = true) :
          ∀ p a, loc.handle (view.embed p) = some a → u.machine.finished a = true := by
        intro p a eq
        cases p
        have same : a = handle := Option.some.inj (eq.symm.trans install)
        exact same ▸ now
      rw [decorated]
      by_cases done : state.machine.finished handle = true
      · simpa [NativeSchedule.run,NativePhysicalCalendar.leafAction,done] using
          And.intro (rest state done inFrame) (And.intro (fun (a : A) (h : state.machine.finished a = true) => h)
            (fun (_ : hi.Admits cap) => complete state done))
      · have live : state.machine.finished handle = false := Bool.eq_false_iff.mpr done
        have limits := inFrame handle owns live
        change (previous (loc.address handle)).endpoint ≤ state.machine.key handle ∧
          state.machine.key handle ≤ cap at limits
        rw [leafFloor] at limits
        let f := ClosedPhysicalRoot.event loc.ports handle (state.machine.key handle) state.book.next
        have pending : (NativePhysicalCalendar.leafAction loc rows site handle cuts).pending state = some f := by
          simp [NativePhysicalCalendar.leafAction,done,f]
        by_cases admits : hi.Admits (state.machine.key handle)
        · have inside : NativeSchedule.Contains lo hi f.key := ⟨limits.1,admits⟩
          have outcome := act_keys loc rows site handle previous cuts {f with serial := serial}
            cap state inFrame increase
          simp only [NativeSchedule.run,pending,ite_eq_left inside]
          exact ⟨rest _ outcome.2.1 outcome.1,outcome.2.2,fun _ => complete _ outcome.2.1⟩
        · have exhausted : hi.endpoint ≤ state.machine.key handle := by
            cases bit : hi.closed
            · exact Classical.not_not.mp (by simpa [Cut.Admits,bit] using admits)
            · exact (lt_of_not_ge (by simpa [Cut.Admits,bit] using admits)).le
          have remains : KeyInterval loc cuts cap state := by
            intro a reg alive
            by_cases same : a = handle
            · subst a
              have current : cuts (loc.address handle) = hi := by rw [placed]; exact view.inside (.vertex m) _
              rw [current]
              exact ⟨exhausted,limits.2⟩
            · exact (other a reg same) ▸ inFrame a reg alive
          have missed : ¬ NativeSchedule.Contains lo hi f.key := fun h => admits h.2
          simp only [NativeSchedule.run,pending,ite_eq_right missed]
          exact ⟨remains,fun _ h => h,fun endReached => False.elim (admits (hi.downward limits.2 endReached))⟩
  | @cell l r j left right p q first later =>
    let mid := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows left
      (view.left (cell := j)).embed (view.left (cell := j)).cuts) serial state
    have beforeLeft := first (view.left (cell := j)) serial state (by rw [View.left_start]; exact inFrame)
    have afterLeft : KeyInterval loc ((view.right (cell := j)).cuts (fun _ => lowerCut j.lower)) cap mid.1 := by
      rw [View.right_start]
      exact beforeLeft.1
    have afterRight := later (view.right (cell := j)) (serial+mid.2.length) mid.1 afterLeft
    simp only [NativePhysicalCalendar.decorate,NativeSchedule.run]
    change KeyInterval loc (view.cuts (fun _ => j.rightCut)) cap _ ∧ _
    rw [← View.right_end (cell := j) view]
    refine ⟨afterRight.1,fun a h => afterRight.2.1 a (beforeLeft.2.1 a h),?_⟩
    intro terminal p a there
    cases p with
    | left site => exact afterRight.2.1 a (beforeLeft.2.2 terminal site a there)
    | right site => exact afterRight.2.2 terminal site a there
  | @next tree lo mid hi early late p q first later =>
    let middle := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows early view.embed view.cuts) serial state
    have step := first view serial state inFrame
    have last := later view (serial+middle.2.length) middle.1 step.1
    exact ⟨last.1,fun a h => last.2.1 a (step.2.1 a h),last.2.2⟩
  | @choose tree lo hi bounds p writes ih => exact ih state view serial state inFrame


private def HasSample {tree : MarkTree.Tree ℝ} (s : State A T tree) : Prop :=
  ∀ a, s.machine.finished a = true → ∃ o ∈ s.samples, o.handle = a

private theorem act_samples {tree : MarkTree.Tree ℝ} (loc : Addressing A T tree) (rows : GraphRows g point)
    (site : Site tree) (a : A) (cuts : Site tree → Cut ℝ) (f : ProxyCalendar.Fire) (s : State A T tree)
    (before : HasSample s) : HasSample (NativePhysicalCalendar.act loc rows site a cuts f s) := by
  let res := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) a f.key s.book
  let updated := {s.machine with body := res.1, finished := fun h => h == a || s.machine.finished h}
  have unchanged (os : List (Offer A)) (m : Machine A (ClosedPhysicalRoot.Book A T)) :
      (os.foldl WindowExhaustion.update m).finished = m.finished := by
    induction os generalizing m with
    | nil => rfl
    | cons q tail ih => exact ih (WindowExhaustion.update m q)
  intro v finished
  change (res.2.foldl WindowExhaustion.update updated).finished v = true at finished
  rw [unchanged res.2 updated] at finished
  by_cases same : v = a
  · subst v
    exact ⟨_,List.mem_cons_self,rfl⟩
  · have was : s.machine.finished v = true := by simpa [updated,same] using finished
    obtain ⟨o,so,whom⟩ := before v was
    exact ⟨o,List.mem_cons_of_mem _ so,whom⟩

private theorem samples_licensed {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full)
    (rows : GraphRows g point) {lo hi} (plan : Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (cuts : (Site tree → Cut ℝ) → Site full → Cut ℝ) :
    ScalarExecution.Licensed (fun s _ t => HasSample s → HasSample t)
      (NativePhysicalCalendar.decorate loc rows plan embed cuts) := by
  induction plan with
  | skip => trivial
  | choose _ later ih => exact fun s => ih s embed cuts
  | @leaf m lo hi bounds template =>
    cases called : loc.handle (embed (.vertex m)) with
    | none => simp [NativePhysicalCalendar.decorate,called,ScalarExecution.Licensed]
    | some a =>
      simp only [NativePhysicalCalendar.decorate,called,ScalarExecution.Licensed,ScalarExecution.SoundAction]
      intro s f _ _ good
      exact act_samples loc rows _ a _ _ s good
  | cell _ _ _ left right => exact ⟨left _ _,right _ _⟩
  | within _ _ _ ih => exact ih embed cuts
  | next _ _ _ first later => exact ⟨first embed cuts,later embed cuts⟩

private theorem samples_run {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full)
    (rows : GraphRows g point) {lo hi} (plan : Plan (State A T full) tree lo hi)
    (view : View full tree) (serial : Nat) (state : State A T full) (start : HasSample state) :
    HasSample (NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan view.embed view.cuts) serial state).1 := by
  have chain := ScalarExecution.executed (fun s _ t => HasSample s → HasSample t)
    (NativePhysicalCalendar.decorate loc rows plan view.embed view.cuts)
    (samples_licensed loc rows plan view.embed view.cuts) serial state
  have keep {a b : State A T full} {n : Nat} {trace : List ProxyCalendar.Fire}
      (run : ScalarExecution.Chain (fun s _ t => HasSample s → HasSample t) n a trace b) :
      HasSample a → HasSample b := by
    induction run with
    | nil => exact id
    | cons _ link _ ih => exact ih ∘ link
  exact keep chain start

/-- Derive every promised real callback from the typed coverage of the
actual native plan and its entry keys, with arbitrary valid physical rows. -/
theorem covers_of_sweep (job : NativeRootForest.Job A T) (rows : GraphRows g point)
    (book : ClosedPhysicalRoot.Book A T)
    (inverse : ∀ site a, job.location.handle site = some a → job.location.address a = site)
    (install : ∀ a, job.handles.Owns a → Installed job.location a)
    (complete : Sweep (State A T job.tree)
      (NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book))) :
    job.Covers rows book := by
  let state := job.initial book
  let view := View.identity job.tree
  let plan := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  have entry : KeyInterval job.location (view.cuts (fun _ => lowerCut (job.opening book)))
      (job.cap book).endpoint state := by
    intro a owns _
    exact job.initial_key_inside book (job.location.address a) a owns
  have endReached : (job.cap book).Admits (job.cap book).endpoint := le_rfl
  have actual := complete.execute job.location rows inverse view book.next state (job.cap book).endpoint entry
  have evidence := samples_run job.location rows plan view book.next state (fun _ h => by contradiction)
  intro a owns
  have retired := actual.2.2 endReached (job.location.address a) a (install a owns)
  exact evidence a retired

end UndirectedSSSP.NativeCalendarCoverage
