import NativeSoftBodySparseOffers
import NativeSoftBodyVisitCursor

/-! The ordinal of each prepared donor row is its positive depth along
the compressed heavy path. A physical callback decodes its registered
exit handle and visits exactly the interval crossed by its online cursor. -/
noncomputable section
set_option maxHeartbeats 1900000
namespace UndirectedSSSP.NativeSoftBodyCursorInstall
open NativeWarmPaths (Spine)
open NativeSoftBodyFusedRoster (Directory prepare target locate)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedLedger (Bill Receipt Sound)
open NativeSoftBodyWarmCoverage (Required Covered)
open MarkTree (Site)

theorem target_depth (p : Spine g) (i : Fin p.width) : p.position (target p i).site=i.val+1 := by
  induction p with
  | leaf => exact Fin.elim0 i
  | left p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change p.position (target p j).site+1=j.val+1+1
      rw [ih]
  | right p ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change p.position (target p j).site+1=j.val+1+1
      rw [ih]

def readExit (width : Nat) (exit : Option (Fin width)) : Nat := exit.elim width (fun i => i.val+1)

theorem exit_depth (p : Spine g) (x : Site g) :
    readExit p.width (locate p x)=p.depth x := by
  induction p with
  | leaf => cases x;rfl
  | left p ih =>
    cases x with
    | right => simp [readExit,locate,Spine.depth,Spine.width,Spine.position]
    | left x =>
      have sub := ih x
      cases at_ : locate p x with
      | none =>
        simp only [readExit,at_,Option.elim_none,Spine.depth] at sub
        simp [readExit,locate,at_,Spine.depth,Spine.position,Spine.width] <;> omega
      | some j =>
        simp only [readExit,at_,Option.elim_some,Spine.depth] at sub
        simp [readExit,locate,at_,Spine.depth,Spine.position,Spine.width] <;> omega
  | right p ih =>
    cases x with
    | left => simp [readExit,locate,Spine.depth,Spine.width,Spine.position]
    | right x =>
      have sub := ih x
      cases at_ : locate p x with
      | none =>
        simp only [readExit,at_,Option.elim_none,Spine.depth] at sub
        simp [readExit,locate,at_,Spine.depth,Spine.position,Spine.width] <;> omega
      | some j =>
        simp only [readExit,at_,Option.elim_some,Spine.depth] at sub
        simp [readExit,locate,at_,Spine.depth,Spine.position,Spine.width] <;> omega

def group (width : Nat) : Nat → Option (Fin width)
  | 0 => none
  | d+1 => if h : d<width then some ⟨d,h⟩ else none

theorem lookup (i : Fin m) : group m (i.val+1)=some i := by simp [group,i.isLt]

variable {g : MarkTree.Tree ℝ} (v : NativeVirtualTree.View g) (p : Spine v.tree)
variable (tickets : Vector (Site v.tree) n) (base : Nat)

theorem row_depth (i : Fin p.width) :
    ((prepare v p tickets base).rows.get i).depth=i.val+1 := by
  let targets := Vector.ofFn (target p)
  have row : (prepare v p tickets base).rows.get i=NativeSoftBodyFusedIntake.row v p (targets.get i) :=
    Vector.getElem_map ..
  rw [row,show targets.get i=target p i from Vector.getElem_ofFn i.isLt]
  exact target_depth p i

def observe {A : Type} {physical : NativeColdGeometry.View A none g}
    (a : At v p physical) (cur : WarmCursor.Cursor) : WarmCursor.Step :=
  WarmCursor.observe cur (readExit p.width a.address.exit)

theorem actual {A : Type} {physical : NativeColdGeometry.View A none g} (a : At v p physical) (cur : WarmCursor.Cursor) :
    (observe v p a cur).visit.exitDepth=p.depth a.localSite := by
  change readExit p.width a.address.exit=p.depth _
  rw [a.address.exits,exit_depth]

structure Output (n m : Nat) where
  state : State n m
  bill : Bill
  lookups : Nat

variable (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (dir : Directory n m)

/-- Only the depths that have just become warm are read. -/
def enter : List Nat → State n m → Output n m
  | [],s => ⟨s,{},0⟩
  | d::ds,s =>
    match group m d with
    | none =>
      let rest := enter ds s
      ⟨rest.state,rest.bill,rest.lookups+1⟩
    | some i =>
      let one := NativeSoftBodyFusedIntake.install owners headers dir.rows s i
      let rest := enter ds one.state
      ⟨rest.state,({work:=one.work,openings:=1,installs:=one.installs} : Bill).add rest.bill,rest.lookups+1⟩

theorem walked (ds : List Nat) (s : State n m) (ok : Sound dir.rows s) :
    let out := enter owners headers dir ds s
    Sound dir.rows out.state ∧ Receipt s out.state out.bill ∧ out.lookups=ds.length ∧ out.state.world=s.world ∧
    (∀j,(s.master.slots.get j).isSome=true → (out.state.master.slots.get j).isSome=true) ∧
    ∀j,j.val+1∈ds → ∀cur,Required owners headers dir cur j → 0<(s.world.donors.bins.get j).count →
      (out.state.master.slots.get j).isSome=true := by
  induction ds generalizing s with
  | nil =>
    exact ⟨ok,NativeSoftBodyFusedLedger.idle s,rfl,rfl,fun _ h => h,by simp⟩
  | cons d ds ih =>
    cases chosen : group m d with
    | none =>
      obtain ⟨valid,paid,reads,world,carry,on⟩ := ih s ok
      simp only [enter,chosen,List.length_cons]
      refine ⟨valid,paid,congrArg (·+1) reads,world,carry,?_⟩
      intro j used cur request stock
      rcases List.mem_cons.mp used with head|tail
      · rw [←head,lookup] at chosen;contradiction
      · exact on j tail cur request stock
    | some i =>
      let one := NativeSoftBodyFusedIntake.install owners headers dir.rows s i
      have step := NativeSoftBodyFusedLedger.opening owners headers dir.rows s ok i
      have same : one.state.world=s.world := NativeSoftBodyWarmCoverage.installedWorld owners headers dir s i
      obtain ⟨valid,paid,reads,world,carry,on⟩ := ih one.state step.1
      simp only [enter,chosen,List.length_cons]
      refine ⟨valid,NativeSoftBodyFusedLedger.compose step.2 paid,congrArg (·+1) reads,world.trans same,
        fun j prior => carry j (NativeSoftBodyWarmCoverage.remains owners headers dir s i j prior),?_⟩
      intro j used cur request stock
      rcases List.mem_cons.mp used with head|tail
      · have agree : j=i := by rw [←head,lookup] at chosen;exact Option.some.inj chosen
        subst i
        exact carry j (NativeSoftBodyWarmCoverage.opened owners headers dir cur s ok.good.world j request stock)
      · exact on j tail cur request (by simpa only [same] using stock)

variable (physical : NativeColdGeometry.View A none g)

def advance (page : NativeSoftBodyWarmProgram.Page room) (owners : Array Nat) (a : At v p physical)
    (cur : WarmCursor.Cursor) (s : State n p.width) :=
  let next := observe v p a cur
  (next,enter owners page (prepare v p tickets base) next.visit.entering s)

theorem advanced (page : NativeSoftBodyWarmProgram.Page room) (owners : Array Nat) (a : At v p physical)
    (cur : WarmCursor.Cursor) (s : State n p.width) (ok : Sound (prepare v p tickets base).rows s)
    (prior : Covered owners page (prepare v p tickets base) cur none s) :
    let dir := prepare v p tickets base
    let (next,out) := advance v p tickets base physical page owners a cur s
    Sound dir.rows out.state ∧ Receipt s out.state out.bill ∧ out.lookups=next.visit.entering.length ∧
      Covered owners page dir next.cursor none out.state := by
  let dir := prepare v p tickets base
  let next := observe v p a cur
  let out := enter owners page dir next.visit.entering s
  obtain ⟨good,paid,reads,world,carry,on⟩ := walked owners page dir next.visit.entering s ok
  refine ⟨good,paid,reads,?_⟩
  intro j quiet req present
  change 0<(out.state.world.donors.bins.get j).count at present
  rw [world] at present
  by_cases existing : (dir.rows.get j).depth≤cur.previous
  · exact carry j (prior j quiet ⟨existing,req.2⟩ present)
  · apply on j _ next.cursor req present
    apply WarmDepths.mem_crossed.mpr
    have depth : (dir.rows.get j).depth=j.val+1 := row_depth v p tickets base j
    have now := req.1
    change (dir.rows.get j).depth≤next.visit.limit at now
    change cur.previous<j.val+1 ∧ j.val+1≤next.visit.limit
    omega

structure Service (n m b : Nat) where
  cursor : WarmCursor.Step
  offers : NativeSoftBodySparseOffers.Served n m b
  bill : Bill
  depthReads : Nat

open scoped NNReal
variable {T : Type} (addr : IndexedPassiveRetirement.Addressing T n) (ports : ClosedPhysicalRoot.Ports A T)

/-- Install cursor crossings and dispatch the actual pending copies against the
same captured page and resulting warm state. The remaining inbox, cold queue,
and forwarded physical addresses all leave in the result. -/
def serve (headers : NativeSoftBodyWarmProgram.Page room) (owners : Array Nat) (a : At v p physical)
    (cur : WarmCursor.Cursor) (s : State n p.width) (cold : HandledHeap.Queue p.width ℝ)
    (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : IndexedPassiveRetirement.Storage n ℝ≥0)
    (test : Fin n→ℝ→Bool) : Service n p.width b :=
  let (next,entered) := advance v p tickets base physical headers owners a cur s
  let updates := NativeSoftBodySparseOffers.raw owners headers (prepare v p tickets base) next.cursor
    addr ports inbox body store test entered.state cold
  ⟨next,updates,entered.bill.add updates.bill,entered.lookups⟩

theorem serviced (page : NativeSoftBodyWarmProgram.Page room) (owners : Array Nat) (a : At v p physical)
    (cur : WarmCursor.Cursor) (s : State n p.width) (cold : HandledHeap.Queue p.width ℝ)
    (inbox : NativeSoftBodyPending.Bank n b) (body : Fin b) (store : IndexedPassiveRetirement.Storage n ℝ≥0)
    (test : Fin n→ℝ→Bool) (ok : Sound (prepare v p tickets base).rows s)
    (old : Covered owners page (prepare v p tickets base) cur none s) (cq : NativeWarmMaster.Valid cold) :
    let dir := prepare v p tickets base
    let out := serve v p tickets base physical addr ports page owners a cur s cold inbox body store test
    Sound dir.rows out.offers.warm ∧ Covered owners page dir out.cursor.cursor none out.offers.warm ∧
      Receipt s out.offers.warm out.bill ∧ NativeWarmMaster.Valid out.offers.cold ∧
      out.offers.inbox=(NativeSoftBodyPending.take inbox body).2 ∧ out.depthReads=out.cursor.visit.entering.length ∧
      out.offers.dispatchChecks≤7*(inbox.pending.get body).length := by
  let dir := prepare v p tickets base
  let folded := advance v p tickets base physical page owners a cur s
  let xs := NativeSoftBodyExpiryGate.quotes addr ports inbox body store test
  obtain ⟨ready,entered,reads,covered⟩ := advanced v p tickets base physical page owners a cur s ok old
  have offers := NativeSoftBodySparseOffers.measured owners page dir folded.1.cursor xs folded.2.state cold ready covered cq
  refine ⟨offers.1,offers.2.1,NativeSoftBodyFusedLedger.compose entered offers.2.2.2.1,offers.2.2.1,rfl,reads,?_⟩
  exact offers.2.2.2.2.2.1.trans (Nat.mul_le_mul_left 7
    (NativeSoftBodySparseOffers.readCount addr ports inbox body store test))

section Registration
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeSoftBodyEntries (Entry)
variable {N M : Nat} {source : Fin N} {edges : InputEdges N M ℝ≥0} {mask : SourceMask edges source}
variable (q : mask.Quotient) (profile : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))

/-- A retained root's actual callback subsequence exhausts its mounted roster.
Every entering depth that the dispatcher decodes occurs at most once. -/
theorem retained (e : Entry q profile D δ ε slot) (site : Handle q D → Option (Site v.tree)) :
    let depth := fun x => (site x).map (fun y => readExit p.width (locate p y))
    let registered := (NativeSoftBodyVisitCursor.roster (NativeColdMount.slots q profile D δ ε slot e.job e.listed)).filterMap depth
    let actual := NativeSoftBodyVisitCursor.history q profile D δ ε slot e depth
    let out := WarmCursor.replay (WarmCursor.prepare p.width registered) actual
    out.sweep.entries.length≤p.width ∧ out.probes≤actual.length+p.width ∧
      ∀i : Fin p.width,out.sweep.entries.count (i.val+1)≤1 := by
  intro depth registered actual out
  have bound (a : Handle q D) (d : Nat) (at_ : depth a=some d) : d≤p.width := by
    obtain ⟨y,_,eq⟩ := Option.map_eq_some_iff.mp at_
    rw [←eq,exit_depth]
    exact Nat.min_le_right _ _
  obtain ⟨same,probes⟩ := NativeSoftBodyVisitCursor.replay q profile D δ ε slot e p.width depth bound
  have fits (d : Nat) (used : d∈actual) : d≤p.width := by
    obtain ⟨a,_,at_⟩ := List.mem_filterMap.mp used
    exact bound a d at_
  change out.sweep=WarmDepths.run actual at same
  rw [same]
  refine ⟨(WarmDepths.transition_work actual).1.le.trans (WarmDepths.peak_le fits),probes,?_⟩
  intro i
  rw [(WarmDepths.transition_once actual (i.val+1) (Nat.zero_lt_succ _)).1]
  split <;> decide
end Registration

end UndirectedSSSP.NativeSoftBodyCursorInstall
