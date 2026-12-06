import NativeArchiveIndex
import NativeRootForest

/-! Execute the typed native interpreter with a direct-address index for the
same physical book. A callback updates the index from its newly written
proposals and returns the same typed reading and physical sample. -/
namespace UndirectedSSSP.IndexedRootForest

open scoped NNReal
open NativeCuts (Cut Clock)
open MarkTree (Site)
open NativeSchedule (Plan Reading Layout)
open NativePhysicalCalendar (Addressing)
open NativeArchiveIndex (Tables Agrees Dispatch)
open ClosedPhysicalRoot (Book Ports)
open PhysicalBusiness (GraphRows)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {r d : Nat} {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

/-- Only the assigned root can have a quote at a dense address. Other
requests, including virtual addresses, retain their supplied force. -/
def quoteAt (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d)
    (root address : Nat) (force : ℝ) : ℝ :=
  if fits : address<d then
    let i : Fin d := ⟨address,fits⟩
    if addrRoot.get i=root then NativeArchiveIndex.quote compare tables force i else force
  else force

noncomputable section

def Routes (addrRoot : Vector Nat d) (address root : Nat) : Prop :=
  ∃ i : Fin d, i.val=address ∧ addrRoot.get i=root

def RoutedArchive (addrRoot : Vector Nat d) (offers : List ProxyCalendar.Offer) : Prop :=
  ∀ offer∈offers, Routes addrRoot offer.destination offer.targetRoot

def RegisteredRows (addrRoot : Vector Nat d) (rows : GraphRows g point) : Prop :=
  ∀ batch∈rows.batches, ∀ row∈batch.rows, ∀ target,
    NativePrices.destination row=some target → Routes addrRoot target.address target.root

abbrev State (A T : Type*) (tree : MarkTree.Tree ℝ) (r d : Nat) :=
  NativePhysicalCalendar.State A T tree × Tables r d

def Valid (addrRoot : Vector Nat d) (book : Book A T) (tables : Tables r d) : Prop :=
  Agrees addrRoot tables book.offers ∧ RoutedArchive addrRoot book.offers

omit [DecidableEq A] in
private theorem work_routed (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (p : Ports A T)
    (rows : GraphRows g point) (registered : RegisteredRows addrRoot rows)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) (tables : Tables r d)
    (prior : RoutedArchive addrRoot book.offers) :
    RoutedArchive addrRoot (NativeArchiveIndex.work compare addrRoot p rows cuts a key book tables).book.offers := by
  let fire := ClosedPhysicalRoot.event p a key book.next
  let snapshot := rows.passive (ClosedPhysicalRoot.gate p cuts) fire book.physical
  let front := fun y => cuts (p.destination y)
  intro o found
  change o ∈ (rows.deliver fire front snapshot).2.map (ScalarExecution.Proposal.written fire) ++ book.offers at found
  rcases List.mem_append.mp found with new | old
  · obtain ⟨q,selected,rfl⟩ := List.mem_map.mp new
    exact NativePrices.delivery_targets rows fire snapshot front (fun f => Routes addrRoot f.address f.root)
      registered q selected
  · exact prior o old

/-- Run the physical callback once, use its local offers in the existing
machine update, and use its new global writes for the archive index. -/
def actWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) {rows : GraphRows g point} (dispatch : Dispatch loc.ports rows)
    (leaf : Site tree) (handle : A)
    (cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire) (state : State A T tree r d) : State A T tree r d :=
  let base := state.1
  let result := NativeArchiveIndex.workWith compare addrRoot dispatch (NativePhysicalCalendar.cutsFor loc cuts)
    handle fire.key base.book state.2
  let sample := result.book.samples.head (by simp [result,NativeArchiveIndex.workWith])
  let reading : Reading tree := ⟨sample.1,leaf,cuts⟩
  let next := {base.machine with body := result.book, finished := fun a => a == handle || base.machine.finished a}
  (⟨result.localRows.foldl WindowExhaustion.update next,
    ⟨handle,reading,base.book.physical,sample.2⟩ :: base.samples⟩,result.tables)

abbrev act (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (rows : GraphRows g point) (leaf : Site tree) (handle : A)
    (cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire) (state : State A T tree r d) :=
  actWith compare addrRoot loc (Dispatch.reference loc.ports rows) leaf handle cuts fire state

theorem actWith_eq (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) {rows : GraphRows g point} (dispatch : Dispatch loc.ports rows)
    (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire)
    (state : State A T tree r d) :
    actWith compare addrRoot loc dispatch leaf handle cuts fire state =
      act compare addrRoot loc rows leaf handle cuts fire state := by
  have exactWork := NativeArchiveIndex.workWith_eq compare addrRoot dispatch
    (NativePhysicalCalendar.cutsFor loc cuts) handle fire.key state.1.book state.2
  unfold actWith
  simp only [exactWork]
  rfl

theorem act_projection (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (rows : GraphRows g point) (leaf : Site tree) (handle : A)
    (cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire) (state : State A T tree r d) :
    (act compare addrRoot loc rows leaf handle cuts fire state).1 =
      NativePhysicalCalendar.act loc rows leaf handle cuts fire state.1 := rfl

theorem act_valid (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) {tree : MarkTree.Tree ℝ}
    (loc : Addressing A T tree) (rows : GraphRows g point) (registered : RegisteredRows addrRoot rows)
    (leaf : Site tree) (handle : A) (cuts : Site tree → Cut ℝ) (fire : ProxyCalendar.Fire)
    (state : State A T tree r d) (valid : Valid addrRoot state.1.book state.2) :
    let next := act compare addrRoot loc rows leaf handle cuts fire state
    Valid addrRoot next.1.book next.2 := by
  let result := NativeArchiveIndex.work compare addrRoot loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts)
    handle fire.key state.1.book state.2
  have sameBook : (act compare addrRoot loc rows leaf handle cuts fire state).1.book=result.book :=
    NativePhysicalCalendar.act_book loc rows leaf handle cuts fire state.1
  change Valid addrRoot (act compare addrRoot loc rows leaf handle cuts fire state).1.book result.tables
  rw [sameBook]
  exact ⟨NativeArchiveIndex.work_agrees compare loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts)
      handle fire.key state.1.book valid.1,
    work_routed compare addrRoot loc.ports rows registered (NativePhysicalCalendar.cutsFor loc cuts)
      handle fire.key state.1.book state.2 valid.2⟩

/-- Traverse the very same typed timing plan. An unresolved leaf does not
touch the index. At a real fired leaf the indexed physical callback runs
with that leaf's inherited native cuts. -/
def runPlanWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    {full : MarkTree.Tree ℝ} (loc : Addressing A T full) {rows : GraphRows g point} (dispatch : Dispatch loc.ports rows) :
    {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} → Plan (NativePhysicalCalendar.State A T full) tree lo hi →
      (Site tree → Site full) → ((Site tree → Cut ℝ) → Site full → Cut ℝ) → Nat → State A T full r d →
      State A T full r d × List (Reading tree)
  | _,_,_,.skip _,_,_,_,state => (state,[])
  | _,_,_,.choose _ current,embed,lift,serial,state =>
    runPlanWith compare addrRoot loc dispatch (current state.1) embed lift serial state
  | _,lo,hi,.leaf m _ _,embed,lift,serial,state => by
    classical
    let leaf := embed (.vertex m)
    exact match loc.handle leaf with
    | none => (state,[])
    | some handle =>
      if state.1.machine.finished handle then (state,[]) else
        let fire := ClosedPhysicalRoot.event loc.ports handle (state.1.machine.key handle) state.1.book.next
        if NativeSchedule.Contains lo hi fire.key then
          let event := {fire with serial := serial}
          (actWith compare addrRoot loc dispatch leaf handle (lift (fun _ => hi)) event state,
            [⟨event,.vertex m,fun _ => hi⟩])
        else (state,[])
  | _,_,_,.cell cell lhs rhs,embed,lift,serial,state =>
    let early := runPlanWith compare addrRoot loc dispatch lhs (embed ∘ Site.left)
      (fun c => lift (PhysicalBusiness.leftView cell c)) serial state
    let late := runPlanWith compare addrRoot loc dispatch rhs (embed ∘ Site.right)
      (fun c => lift (PhysicalBusiness.rightView cell c)) (serial+early.2.length) early.1
    (late.1,early.2.map (NativeSchedule.fromLeft cell) ++ late.2.map (NativeSchedule.fromRight cell))
  | _,_,_,.within _ inner _,embed,lift,serial,state =>
    runPlanWith compare addrRoot loc dispatch inner embed lift serial state
  | _,_,_,.next first _ last,embed,lift,serial,state =>
    let early := runPlanWith compare addrRoot loc dispatch first embed lift serial state
    let late := runPlanWith compare addrRoot loc dispatch last embed lift (serial+early.2.length) early.1
    (late.1,early.2++late.2)

theorem runPlanWith_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) {rows : GraphRows g point}
    (dispatch : Dispatch loc.ports rows) (registered : RegisteredRows addrRoot rows) {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan (NativePhysicalCalendar.State A T full) tree lo hi) (embed : Site tree → Site full)
    (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) (serial : Nat) (state : State A T full r d)
    (valid : Valid addrRoot state.1.book state.2) :
    let out := runPlanWith compare addrRoot loc dispatch plan embed lift serial state
    (out.1.1,out.2)=NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan embed lift) serial state.1 ∧
      Valid addrRoot out.1.1.book out.1.2 := by
  classical
  induction plan generalizing serial state with
  | skip bounds => exact ⟨rfl,valid⟩
  | choose bounds current ih => exact ih state.1 embed lift serial state valid
  | @leaf m lo hi bounds original =>
    cases assigned : loc.handle (embed (.vertex m)) with
    | none => simpa [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run,assigned] using
        (show (state.1,([] : List (Reading (.vertex m))))=(state.1,[]) ∧
          Valid addrRoot state.1.book state.2 from ⟨rfl,valid⟩)
    | some handle =>
      by_cases done : state.1.machine.finished handle=true
      · simp [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
          assigned,done,valid]
      · let f := ClosedPhysicalRoot.event loc.ports handle (state.1.machine.key handle) state.1.book.next
        by_cases inside : NativeSchedule.Contains lo hi f.key
        · have expected := act_valid compare addrRoot loc rows registered (embed (.vertex m)) handle
            (lift (fun _ => hi)) {f with serial := serial} state valid
          simpa [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
            assigned,done,←show f=ClosedPhysicalRoot.event loc.ports handle (state.1.machine.key handle) state.1.book.next from rfl,
            inside,actWith_eq,act_projection] using expected
        · simp [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run,NativePhysicalCalendar.leafAction,
            assigned,done,←show f=ClosedPhysicalRoot.event loc.ports handle (state.1.machine.key handle) state.1.book.next from rfl,
            inside,valid]
  | @cell l r cell lhs rhs il ir =>
    let takeL := embed ∘ Site.left
    let takeR := embed ∘ Site.right
    let cutsL := fun c => lift (PhysicalBusiness.leftView cell c)
    let cutsR := fun c => lift (PhysicalBusiness.rightView cell c)
    let early := runPlanWith compare addrRoot loc dispatch lhs takeL cutsL serial state
    obtain ⟨first,continued⟩ := il takeL cutsL serial state valid
    obtain ⟨last,correct⟩ := ir takeR cutsR (serial+early.2.length) early.1 continued
    refine ⟨?_,correct⟩
    simp only [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run]
    rw [←first,←last]
  | within lower inner upper ih => exact ih embed lift serial state valid
  | next first gap last il ir =>
    let early := runPlanWith compare addrRoot loc dispatch first embed lift serial state
    obtain ⟨left,continued⟩ := il embed lift serial state valid
    obtain ⟨right,correct⟩ := ir embed lift (serial+early.2.length) early.1 continued
    refine ⟨?_,correct⟩
    simp only [runPlanWith,NativePhysicalCalendar.decorate,NativeSchedule.run]
    rw [←left,←right]

abbrev runPlan (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows g point)
    {lo : ℝ} {hi : Cut ℝ} (plan : Plan (NativePhysicalCalendar.State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ)
    (serial : Nat) (state : State A T full r d) :=
  runPlanWith compare addrRoot loc (Dispatch.reference loc.ports rows) plan embed lift serial state

theorem runPlan_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d)
    {full tree : MarkTree.Tree ℝ} (loc : Addressing A T full) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan (NativePhysicalCalendar.State A T full) tree lo hi) (embed : Site tree → Site full)
    (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ) (serial : Nat) (state : State A T full r d)
    (valid : Valid addrRoot state.1.book state.2) :
    let out := runPlan compare addrRoot loc rows plan embed lift serial state
    (out.1.1,out.2)=NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan embed lift) serial state.1 ∧
      Valid addrRoot out.1.1.book out.1.2 :=
  runPlanWith_exact compare addrRoot loc (Dispatch.reference loc.ports rows) registered plan embed lift serial state valid

private theorem current_outside (address : Nat) (force : ℝ) (offers : List ProxyCalendar.Offer)
    (outside : ∀ o∈offers, o.destination≠address) : ScalarExecution.current address force offers=force := by
  induction offers with
  | nil => rfl
  | cons o rest ih =>
    have head := outside o (by simp)
    have tail := ih (fun a ha => outside a (List.mem_cons_of_mem _ ha))
    simp [ScalarExecution.current,head,tail]

omit [DecidableEq A] [DecidableEq T] in
private theorem key_outside (p : Ports A T) (force : Book A T → A → ℝ) (book : Book A T) (a : A)
    (outside : ∀ o∈book.offers, o.targetRoot=p.root → o.destination≠(p.template a).address) :
    ArchiveRoot.key p force book a=force book a := by
  unfold ArchiveRoot.key
  apply current_outside
  intro o found
  have mem := List.mem_filter.mp found
  exact outside o mem.1 (by simpa using mem.2)

omit [DecidableEq A] [DecidableEq T] in
theorem quoteAt_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d)
    (p : Ports A T) (force : Book A T → A → ℝ) (book : Book A T) (a : A)
    (valid : Valid addrRoot book tables) :
    quoteAt compare addrRoot tables p.root (p.template a).address (force book a)=ArchiveRoot.key p force book a := by
  by_cases fits : (p.template a).address<d
  · let i : Fin d := ⟨(p.template a).address,fits⟩
    by_cases owns : addrRoot.get i=p.root
    · simpa [quoteAt,fits,show (⟨(p.template a).address,fits⟩ : Fin d)=i from rfl,owns] using
        NativeArchiveIndex.quote_exact compare p force book valid.1 a i rfl owns
    · have empty : ArchiveRoot.key p force book a=force book a := by
        apply key_outside
        intro o present sameRoot sameAddress
        obtain ⟨j,atJ,owner⟩ := valid.2 o present
        have equal : j=i := Fin.ext (atJ.trans sameAddress)
        exact owns (equal ▸ owner.trans sameRoot)
      simp [quoteAt,fits,show (⟨(p.template a).address,fits⟩ : Fin d)=i from rfl,owns,empty]
  · have empty : ArchiveRoot.key p force book a=force book a := by
      apply key_outside
      intro o present _ sameAddress
      obtain ⟨j,atJ,_⟩ := valid.2 o present
      exact fits (atJ.trans sameAddress ▸ j.isLt)
    simp [quoteAt,fits,empty]

def quoted (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d)
    (job : NativeRootForest.Job A T) (book : Book A T) (a : A) : ℝ :=
  quoteAt compare addrRoot tables job.id (job.location.ports.template a).address (job.force book a)

omit [DecidableEq A] [DecidableEq T] in
theorem quoted_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (tables : Tables r d)
    (job : NativeRootForest.Job A T) (book : Book A T) (valid : Valid addrRoot book tables) :
    quoted compare addrRoot tables job book=job.quote book := by
  funext a
  exact quoteAt_exact compare addrRoot tables job.location.ports job.force book a valid

private def runFromWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    {rows : GraphRows g point} (dispatch : Dispatch job.location.ports rows) (book : Book A T) (tables : Tables r d) (price : A → ℝ)
    (bounds : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.handles price).1).Included
      ⟨(ArchiveRoot.extrema job.handles price).2,true⟩) : NativeRootForest.Executed A T × Tables r d :=
  let window := ArchiveRoot.extrema job.handles price
  let initial := NativePhysicalCalendar.initial book price window.1
  let code := NativeSchedule.compile (job.layout book) window.1 ⟨window.2,true⟩ bounds
  let result := runPlanWith compare addrRoot job.location dispatch code id id book.next (initial,tables)
  (⟨job,book,(result.1.1,result.2)⟩,result.1.2)

private theorem runFromWith_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    {rows : GraphRows g point} (dispatch : Dispatch job.location.ports rows) (registered : RegisteredRows addrRoot rows)
    (book : Book A T) (tables : Tables r d) (price : A → ℝ) (valid : Valid addrRoot book tables)
    (priceEq : price=job.quote book)
    (bounds : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.handles price).1).Included
      ⟨(ArchiveRoot.extrema job.handles price).2,true⟩) :
    let result := runFromWith compare addrRoot job dispatch book tables price bounds
    result.1=job.run rows book ∧ Valid addrRoot result.1.after result.2 := by
  subst price
  let code := NativeSchedule.compile (job.layout book) (job.opening book) (job.cap book) bounds
  obtain ⟨project,next⟩ := runPlanWith_exact compare addrRoot job.location dispatch registered code id id book.next
    (job.initial book,tables) valid
  exact ⟨congrArg (fun out => (⟨job,book,out⟩ : NativeRootForest.Executed A T)) project,next⟩

def runJobWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    {rows : GraphRows g point} (dispatch : Dispatch job.location.ports rows) (book : Book A T) (tables : Tables r d) (valid : Valid addrRoot book tables) :
    NativeRootForest.Executed A T × Tables r d := by
  let key := quoted compare addrRoot tables job book
  have bounds : (NativeSchedule.lowerCut (ArchiveRoot.extrema job.handles key).1).Included
      ⟨(ArchiveRoot.extrema job.handles key).2,true⟩ := by
    rw [show key=job.quote book from quoted_exact compare addrRoot tables job book valid]
    exact job.window_bounds book
  exact runFromWith compare addrRoot job dispatch book tables key bounds

theorem runJobWith_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    {rows : GraphRows g point} (dispatch : Dispatch job.location.ports rows) (registered : RegisteredRows addrRoot rows) (book : Book A T)
    (tables : Tables r d) (valid : Valid addrRoot book tables) :
    let result := runJobWith compare addrRoot job dispatch book tables valid
    result.1=job.run rows book ∧ Valid addrRoot result.1.after result.2 :=
  runFromWith_exact compare addrRoot job dispatch registered book tables _ valid
    (quoted_exact compare addrRoot tables job book valid) _

abbrev runJob (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    (rows : GraphRows g point) (book : Book A T) (tables : Tables r d) (valid : Valid addrRoot book tables) :=
  runJobWith compare addrRoot job (Dispatch.reference job.location.ports rows) book tables valid

theorem runJob_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (job : NativeRootForest.Job A T)
    (rows : GraphRows g point) (registered : RegisteredRows addrRoot rows) (book : Book A T)
    (tables : Tables r d) (valid : Valid addrRoot book tables) :
    let result := runJob compare addrRoot job rows book tables valid
    result.1=job.run rows book ∧ Valid addrRoot result.1.after result.2 :=
  runJobWith_exact compare addrRoot job (Dispatch.reference job.location.ports rows) registered book tables valid

structure Job (A T : Type*) (r : Nat) where
  original : NativeRootForest.Job A T
  root : Fin r
  named : root.val=original.id

structure Result (A T : Type*) (r : Nat) (addrRoot : Vector Nat d) where
  output : NativeRootForest.Result A T
  tables : Tables r d
  valid : Valid addrRoot output.book tables

/-- Process the same heterogeneous jobs and indexed activation checks
using a delivery implementation for each installed job. -/
def runJobsWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (sourceFlags : Vector Bool r) :
    (jobs : List (Job A T r)) →
      (∀ j ∈ jobs, Dispatch j.original.location.ports rows) →
      (book : Book A T) → (tables : Tables r d) →
      Valid addrRoot book tables → Result A T r addrRoot
  | [],_,book,tables,ok => ⟨⟨book,[]⟩,tables,ok⟩
  | job::later,dispatch,book,tables,ok =>
    let restDispatch := fun j found => dispatch j (List.mem_cons_of_mem _ found)
    if NativeArchiveIndex.enabled sourceFlags tables job.root then
      let writer := dispatch job (List.mem_cons_self ..)
      let current := runJobWith compare addrRoot job.original writer book tables ok
      let good := (runJobWith_exact compare addrRoot job.original writer registered book tables ok).2
      let rest := runJobsWith compare addrRoot rows registered sourceFlags later restDispatch current.1.after current.2 good
      ⟨⟨rest.output.book,current.1::rest.output.opened⟩,rest.tables,rest.valid⟩
    else runJobsWith compare addrRoot rows registered sourceFlags later restDispatch book tables ok

theorem runJobsWith_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (dispatch : ∀ j ∈ jobs, Dispatch j.original.location.ports rows)
    (book : Book A T) (tables : Tables r d) (valid : Valid addrRoot book tables) :
    (runJobsWith compare addrRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs dispatch book tables valid).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) book := by
  induction jobs generalizing book tables with
  | nil => rfl
  | cons job later ih =>
    let writer := dispatch job (List.mem_cons_self ..)
    let restDispatch := fun j found => dispatch j (List.mem_cons_of_mem _ found)
    have guard := (NativeArchiveIndex.enabled_exact seeds book valid.1 job.root).trans
      (congrArg (GraphForest.rootEnabled seeds book) job.named)
    by_cases active : NativeArchiveIndex.enabled (NativeArchiveIndex.seeds r seeds) tables job.root=true
    · have openRoot : GraphForest.rootEnabled seeds book job.original.id=true := guard.symm.trans active
      let current := runJobWith compare addrRoot job.original writer book tables valid
      have now := runJobWith_exact compare addrRoot job.original writer registered book tables valid
      have next := ih restDispatch current.1.after current.2 now.2
      have before : current.1=job.original.run rows book := now.1
      simp only [runJobsWith,active,ite_true,List.map_cons,NativeRootForest.run,openRoot]
      rw [next,before]
    · have cold : ¬GraphForest.rootEnabled seeds book job.original.id=true := fun e => active (guard.trans e)
      simpa [runJobsWith,NativeRootForest.run,active,cold] using ih restDispatch book tables valid

abbrev runJobs (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (sourceFlags : Vector Bool r)
    (jobs : List (Job A T r)) (book : Book A T) (tables : Tables r d)
    (valid : Valid addrRoot book tables) :=
  runJobsWith compare addrRoot rows registered sourceFlags jobs
    (fun job _ => Dispatch.reference job.original.location.ports rows) book tables valid

theorem runJobs_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (book : Book A T) (tables : Tables r d) (valid : Valid addrRoot book tables) :
    (runJobs compare addrRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs book tables valid).output =
      NativeRootForest.run rows seeds (jobs.map Job.original) book :=
  runJobsWith_exact compare addrRoot rows registered seeds jobs _ book tables valid

/-- Build the dense activation and price tables once, then process all roots
without reindexing the old ledger at any later root. -/
def runWith (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (dispatch : ∀ j ∈ jobs, Dispatch j.original.location.ports rows)
    (book : Book A T) (routed : RoutedArchive addrRoot book.offers) : Result A T r addrRoot :=
  runJobsWith compare addrRoot rows registered (NativeArchiveIndex.seeds r seeds) jobs dispatch book
    (NativeArchiveIndex.build compare r addrRoot book.offers)
    ⟨NativeArchiveIndex.build_agrees compare r addrRoot book.offers,routed⟩

theorem runWith_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (dispatch : ∀ j ∈ jobs, Dispatch j.original.location.ports rows)
    (book : Book A T) (routed : RoutedArchive addrRoot book.offers) :
    (runWith compare addrRoot rows registered seeds jobs dispatch book routed).output=
      NativeRootForest.run rows seeds (jobs.map Job.original) book :=
  runJobsWith_exact compare addrRoot rows registered seeds jobs dispatch book _ _

abbrev run (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (book : Book A T) (routed : RoutedArchive addrRoot book.offers) :=
  runWith compare addrRoot rows registered seeds jobs
    (fun job _ => Dispatch.reference job.original.location.ports rows) book routed

theorem run_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r))
    (book : Book A T) (routed : RoutedArchive addrRoot book.offers) :
    (run compare addrRoot rows registered seeds jobs book routed).output=
      NativeRootForest.run rows seeds (jobs.map Job.original) book :=
  runWith_exact compare addrRoot rows registered seeds jobs _ book routed

theorem run_initial_exact (compare : DecidableLE ℝ) (addrRoot : Vector Nat d) (rows : GraphRows g point)
    (registered : RegisteredRows addrRoot rows) (seeds : List Nat) (jobs : List (Job A T r)) (source : T) :
    (run compare addrRoot rows registered seeds jobs (GraphForest.initial source)
      (by simp [RoutedArchive,GraphForest.initial])).output=
      NativeRootForest.run rows seeds (jobs.map Job.original) (GraphForest.initial source) :=
  run_exact compare addrRoot rows registered seeds jobs (GraphForest.initial source) _

section Roles

open NativeRoles (Address Placement ReadyPlacement)

variable {n m k : Nat} {source : Fin n} {es : OriginalMarks.Original n m}
variable {prepared : OriginalMarks.Prepared es source k}

/-- Build the root table in the physical role numbering. The inverse
address is decoded from its vertex and role number without a search. -/
def roleRoots (source : Fin n) (placement : Placement n) : Vector Nat (8*n) :=
  Vector.ofFn fun i => placement.root (Address.decode source i.val)

private theorem role_fire_routed {width : Nat} (source : Fin n) (cache : NativeRoles.Table n width)
    (placement : Placement n) (a : Address n) :
    Routes (roleRoots source placement) (NativeRoles.fire cache placement a).address
      (NativeRoles.fire cache placement a).root := by
  refine ⟨a.index,rfl,?_⟩
  calc
    (roleRoots source placement).get a.index = placement.root (Address.decode source a.index.val) :=
      Vector.getElem_ofFn a.index.isLt
    _ = placement.root a := congrArg placement.root (Address.decode_index source a)

/-- All scalar targets emitted by the native row compiler use the table's
actual root. This includes the extra host-wake rows. -/
theorem compile_registered (geometry : HardeningPipeline.Geometry es prepared) (factor : ℝ≥0)
    (placement : Placement n) (ready : NativeRoles.Operation (HardeningPipeline.edges es) → Option ReadyPlacement) :
    RegisteredRows (roleRoots source placement) (NativeRoles.compile geometry factor placement ready) := by
  let cache := NativeRoles.table geometry
  have literal (op : NativeRoles.Operation (HardeningPipeline.edges es)) (target : ProxyCalendar.Fire)
      (found : NativePrices.destination (op.row cache placement)=some target) :
      Routes (roleRoots source placement) target.address target.root := by
    unfold NativeRoles.Operation.row at found
    split at found
    · simp [NativePrices.destination] at found
    · cases Option.some.inj found
      exact role_fire_routed source cache placement op.head
  intro batch found row member target atTarget
  rcases List.mem_append.mp found with original | woke
  · obtain ⟨op,_,sent⟩ := List.mem_filterMap.mp original
    unfold NativeRoles.Operation.batch at sent
    split at sent
    · contradiction
    · cases Option.some.inj sent
      have same := List.mem_singleton.mp member
      subst row
      exact literal op target atTarget
    · cases Option.some.inj sent
      have same := List.mem_singleton.mp member
      subst row
      exact literal op target atTarget
    · obtain ⟨place,_,eq⟩ := Option.mem_map.mp sent
      subst batch
      have same := List.mem_singleton.mp member
      subst row
      exact literal op target atTarget
  · obtain ⟨wake,_,rfl⟩ := List.mem_map.mp woke
    have same := List.mem_singleton.mp member
    subst row
    cases Option.some.inj atTarget
    exact role_fire_routed source cache placement ⟨wake.guest,.late⟩

end Roles

end

end UndirectedSSSP.IndexedRootForest
