import NativeSoftBodyFusedHook

/-! A positive master decision sweeps its own handled donor at the tagged
dispatch cut. Released tickets read their finer LCA from the physical
registers. The world advances its actual fresh occurrence and cohort
ledger, and the chosen master's proxy is detached in the same step. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedDonor
open NativeCutPatches (Index Path index)
open NativeGroupCuts (Group hanging)
open NativeWarmPaths (Spine lightChildren)
open NativeSoftBodyFusedHook (Target)
open NativeWarmProjection (region)
open NativeWarmHook (Decision)
open NativeWarmCharges (Store energy)
open NativeCutTable (Face)
open NativeClockLCA (offset)
open NativeBodyDonors (World treeCharge)
open NativeOwnerLedger (Interval)
open NativeCuts (Cut)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def interval : {g : MarkTree.Tree ℝ} → Group g → Index g → Nat → Interval
  | _,.first,.node lw _ _ _,lo => (lo,lo+lw.count)
  | _,.last,.node lw rw _ _,lo => (lo+lw.count,lo+lw.count+rw.count)
  | _,.left a,.node _ _ l _,lo => interval a l lo
  | _,.right a,.node lw _ _ r,lo => interval a r (lo+lw.count)

theorem first_edge (idx : Index g) (x : MarkTree.Site g) (a : Group g) (lo : Nat)
    (chosen : hanging (NativeWarmPaths.spine idx) x=some a) :
    (lightChildren idx x lo).head?=some (interval a idx lo) := by
  induction idx generalizing lo with
  | leaf => cases x;contradiction
  | node lw rw li ri il ir =>
    by_cases leftHeavy : rw.count≤lw.count
    · cases x with
      | left x =>
        obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [NativeWarmPaths.spine,leftHeavy,ite_true,hanging] using chosen)
        simpa only [lightChildren,leftHeavy,ite_true,interval] using il x b lo found
      | right x =>
        obtain rfl : Group.last=a := Option.some.inj (by simpa only [NativeWarmPaths.spine,leftHeavy,ite_true,hanging] using chosen)
        simp [lightChildren,leftHeavy,interval]
    · cases x with
      | left x =>
        obtain rfl : Group.first=a := Option.some.inj (by simpa only [NativeWarmPaths.spine,leftHeavy,ite_false,hanging] using chosen)
        simp [lightChildren,leftHeavy,interval]
      | right x =>
        obtain ⟨b,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [NativeWarmPaths.spine,leftHeavy,ite_false,hanging] using chosen)
        simpa only [lightChildren,leftHeavy,ite_false,interval] using ir x b (lo+lw.count) found

def fine (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (frames : Array Face)
    (whereAt target : Nat) (value : ℝ) :=
  (NativeSoftBodyFrameRead.read src dir frames whereAt target).any (fun cut => NativePassiveDeltas.admitted compare cut value)

theorem fine_exact (compare : DecidableLE ℝ) (src : NativeSoftBodyActiveFrames.Source g)
    (physical : NativeColdGeometry.View A none g) (path : Path g)
    (data : Array Face) (live : NativeCappedFrameQuery.Live data physical path 0) (t : MarkTree.Site g) (value : ℝ) :
    fine compare src.index (NativeCappedFrameOwners.build physical (index g)) data (offset path.site) (offset t) value=true ↔
      (path.cuts t).Admits value := by
  simp only [fine,src.exact,NativeSoftBodyFrameRead.actual physical (index g) data path live t,Option.any_some]
  exact NativePassiveDeltas.admitted_iff ..

structure State (n m : Nat) where
  world : World n m ℝ
  master : Store m

def potential (s : State n m) := NativeDonorBank.potential s.world.donors+energy m s.master

structure Result (n m : Nat) where
  state : State n m
  hooks : List (NativeOwnerLedger.Hook n)
  work : Nat
  released : Nat
  restore : Nat

structure Page (n m : Nat) where
  ranges : Vector Interval m
  slots : Vector Nat n

def sweep (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat)
    (frames : Array Face) (whereAt : Nat) (page : Page n m) (s : State n m) (i : Fin m) (cut : Cut ℝ) :=
  let bin := s.world.donors.bins.get i
  let released := fun t => (bin.donor.key.get t).any (fine compare src dir frames whereAt (page.slots.get t))
  NativeBodyDonors.step s.world (.occurrence i cut.endpoint cut.closed [] (page.ranges.get i) released)

def apply (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face)
    (whereAt : Nat) (page : Page n m) (s : State n m) : Decision m → Result n m
  | .stop => ⟨s,[],1,0,0⟩
  | .update act =>
    let out := NativeWarmCharges.step m s.master act
    ⟨⟨s.world,out.state⟩,[],out.work+1,0,0⟩
  | .release i cut =>
    let out := sweep compare src dir data whereAt page s i cut
    let fix := NativeWarmCharges.step m s.master ⟨i,.detach⟩
    ⟨⟨out.world,fix.state⟩,out.hooks,out.work+fix.work+1,out.released,out.restore⟩

def step (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face)
    (whereAt : Nat) (key : ℝ) (hook : NativeSoftBodyFusedMaster.Hook) (page : Page n m)
    (groups : Vector NativeSoftBodyFusedRegions.Descriptor m) (s : State n m) :=
  apply compare src dir data whereAt page s (NativeSoftBodyFusedMaster.inspect src dir data whereAt key hook s.master groups)

structure Good (s : State n m) : Prop where
  world : NativeBodyDonors.Good s.world
  master : NativeWarmCharges.Good s.master

structure Paid (s : State n m) (result : Result n m) : Prop where
  valid : Good result.state
  route : result.state.world.routes=NativeOwnerLedger.execute s.world.routes result.hooks
  charged : result.work+potential result.state+771*result.restore+1294*treeCharge s.world≤
    potential s+47+8*result.released+1294*treeCharge result.state.world

private theorem fix_paid (s : Store m) (good : NativeWarmCharges.Good s) (act : NativeWarmCharges.Action m)
    (valid : NativeWarmCharges.Admissible (s.slots.get act.group) act.op)
    (kind : act.op=.detach ∨ ∃base cut,act.op=.reject base cut) :
    let out := NativeWarmCharges.step m s act
    NativeWarmCharges.Good out.state ∧ out.work+energy m out.state≤energy m s+31 := by
  have held := NativeWarmCharges.step_paid good act m
    (by simpa using Finset.card_le_univ (HandledHeap.liveSet s.master.forest)) valid
  have no : (NativeWarmCharges.step m s act).installs=0 := by
    change (NativeWarmCharges.choose (s.slots.get act.group) act.op).2=0
    rcases kind with gone|⟨base,cut,rej⟩
    · rw [gone];cases s.slots.get act.group <;> rfl
    · rw [rej];cases s.slots.get act.group with
      | none => rfl
      | some e => cases tag : e.status.uncorrected <;> simp [NativeWarmCharges.choose,tag]
  simpa only [no,Nat.mul_zero,Nat.add_zero] using held

private theorem applied (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat)
    (data : Array Face) (whereAt : Nat) (page : Page n m) (s : State n m) (good : Good s) (decision : Decision m)
    (legal : ∀act,decision=.update act → NativeWarmCharges.Admissible (s.master.slots.get act.group) act.op ∧
      ∃base cut,act.op=.reject base cut) :
    Paid s (apply compare src dir data whereAt page s decision) := by
  cases decision with
  | stop => exact ⟨good,rfl,by simp [apply];omega⟩
  | update act =>
    obtain ⟨ok,kind⟩ := legal act rfl
    obtain ⟨valid,work⟩ := fix_paid s.master good.master act ok (.inr kind)
    refine ⟨⟨good.world,valid⟩,rfl,?_⟩
    simp only [apply,potential,Nat.mul_zero,Nat.add_zero]
    omega
  | release i cut =>
    let bin := s.world.donors.bins.get i
    let ready := fun t => (bin.donor.key.get t).any (fine compare src dir data whereAt (page.slots.get t))
    let action := NativeBodyDonors.Event.occurrence i cut.endpoint cut.closed [] (page.ranges.get i) ready
    let out := sweep compare src dir data whereAt page s i cut
    let detached : NativeWarmCharges.Action m := ⟨i,.detach⟩
    let fix := NativeWarmCharges.step m s.master detached
    have bill := NativeBodyDonors.step_checked s.world good.world action
    obtain ⟨valid,work⟩ := fix_paid s.master good.master detached (by cases s.master.slots.get i <;> trivial) (.inl rfl)
    refine ⟨⟨bill.valid,valid⟩,bill.route,?_⟩
    have paid := bill.measured
    change out.work+NativeDonorBank.potential out.world.donors+771*out.restore+1294*treeCharge s.world≤
      NativeDonorBank.potential s.world.donors+15*1+57*0+8*out.released+1294*treeCharge out.world at paid
    change fix.work+energy m fix.state≤energy m s.master+31 at work
    change out.work+fix.work+1+(NativeDonorBank.potential out.world.donors+energy m fix.state)+771*out.restore+1294*treeCharge s.world≤
      NativeDonorBank.potential s.world.donors+energy m s.master+47+8*out.released+1294*treeCharge out.world
    omega

/-- The retained leaf provides the legality of a correction. The donor's
threshold, capacities, fresh occurrence and entropy increment all come
from the pending heaps and the selected physical observation. -/
theorem paid (compare : DecidableLE ℝ) (v : NativeVirtualTree.View g) (src : NativeSoftBodyActiveFrames.Source g)
    (p : Spine v.tree) (physical : NativeColdGeometry.View A none g)
    {leaf : NativeColdGeometry.View A tag (.vertex bit)} {id parent room}
    (c : NativeSoftBodyFusedTraversal.Cursor physical leaf id parent room)
    (fit : NativeSoftBodyFusedProgram.TerminalAt (.leaf bit) leaf id) (space : id<room)
    {w : NativeClockMachine.Parent k} (within : NativeSoftBodyObservedPath.Packed c.pos w)
    (ask : ℝ) (event : ProxyCalendar.Fire) (picked : NativeColdObservation.selected w ask=some event.key)
    (x : MarkTree.Site v.tree) (belongs : v.site x=c.pos.native.embed (.vertex bit))
    (targets : Vector (Target p) m) (ticketSlots : Vector Nat n) (base : Nat) (s : State n m) (good : Good s)
    (shape : ∀i e,s.master.slots.get i=some e → e.left=NativeWarmHook.side (targets.get i).group ∧
      e.width=NativeWarmHook.pitch (targets.get i).group) :
    let page := ⟨targets.map (fun t => interval t.group (index v.tree) base),ticketSlots⟩
    Paid s (step compare src.index (NativeCappedFrameOwners.build physical (index g)) (NativeSoftBodyFusedTraversal.terminal c w.hi).frames
      (offset (v.site x)) event.key (NativeSoftBodyFusedMaster.hook v p x) page (NativeSoftBodyFusedHook.descriptors v p targets) s) := by
  intro page
  apply applied _ _ _ _ _ _ _ good
  intro act chosen
  exact ⟨NativeSoftBodyFusedHook.correction v src p physical c fit space within ask event picked x belongs targets s.master good.master shape act chosen,
    NativeSoftBodyFusedMaster.update_shape _ _ _ _ _ _ _ _ act chosen⟩

def Synced (s : State n m) : Prop :=
  NativeSoftBodyPriorityUpdates.Synced ⟨s.world.donors,s.master⟩

/-- The physical master can detach a donor only after that donor actually
supplies a ticket. Its installed minimum witnesses a handle in the first
threshold sweep, including for an open cut. -/
theorem productive (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat)
    (data : Array Face) (whereAt : Nat) (key : ℝ) (h : NativeSoftBodyFusedMaster.Hook) (page : Page n m)
    (groups : Vector NativeSoftBodyFusedRegions.Descriptor m) (s : State n m) (good : Good s)
    (match_ : Synced s) (i : Fin m) (cut : Cut ℝ)
    (won : NativeSoftBodyFusedMaster.inspect src dir data whereAt key h s.master groups=.release i cut) :
    0<(step compare src dir data whereAt key h page groups s).released := by
  obtain ⟨e,stored,accepted⟩ := NativeSoftBodyFusedMaster.release_min _ _ _ _ _ _ _ _ _ _ won
  obtain ⟨x,found⟩ := (match_ i e stored).1
  let bin := s.world.donors.bins.get i
  let ready := fun t => (bin.donor.key.get t).any (fine compare src dir data whereAt (page.slots.get t))
  let req := NativeBodyDonors.request i cut.endpoint cut.closed [] (page.ranges.get i) ready
  have down : HeapThresholdReport.Downward req.admit := by
    cases tag : cut.closed
    · simpa only [req,NativeBodyDonors.request,tag,Bool.false_eq_true,ite_false] using HeapThresholdDrain.open_cut cut.endpoint
    · simpa only [req,NativeBodyDonors.request,tag,ite_true] using HeapThresholdDrain.closed_cut cut.endpoint
  have allow : req.admit e.minimum=true := by
    cases tag : cut.closed <;> simpa [req,NativeBodyDonors.request,Cut.Admits,tag] using accepted
  have ok := good.world.bank.local_ i
  let first := HeapDonorOccurrence.start bin.count bin.donor req.admit bin.marks
  have hit : x∈first.released := (HeapDonorOccurrence.start_holds ok.valid ok.cert down bin.count ok.count.le bin.marks ok.free).2.2 x |>.mpr ⟨_,found,allow⟩
  rw [step,won]
  change 0<(first.released++_).length
  exact List.length_pos_of_mem (List.mem_append_left _ hit)

theorem synced (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat)
    (data : Array Face) (whereAt : Nat) (key : ℝ) (h : NativeSoftBodyFusedMaster.Hook) (page : Page n m)
    (groups : Vector NativeSoftBodyFusedRegions.Descriptor m) (s : State n m) (matched : Synced s) :
    Synced (step compare src dir data whereAt key h page groups s).state := by
  unfold step
  cases dec : NativeSoftBodyFusedMaster.inspect src dir data whereAt key h s.master groups with
  | stop => exact matched
  | update a =>
    obtain ⟨base,cut,kind⟩ := NativeSoftBodyFusedMaster.update_shape _ _ _ _ _ _ _ _ a dec
    intro j e seen
    change (NativeDonorBank.set s.master.slots a.group (NativeWarmCharges.choose (s.master.slots.get a.group) a.op).1).get j=some e at seen
    rw [NativeDonorBank.read_set] at seen
    by_cases eq : j=a.group
    · subst j
      rw [ite_eq_left rfl,kind] at seen
      cases old : s.master.slots.get a.group with
      | none => simp [old,NativeWarmCharges.choose] at seen
      | some prior =>
        have before := matched a.group prior old
        cases tag : prior.status.uncorrected <;> simp [old,NativeWarmCharges.choose,tag] at seen <;> cases seen <;> exact before
    · exact matched j e (by simpa only [ite_eq_right eq] using seen)
  | release i cut =>
    intro j e seen
    change (NativeDonorBank.set s.master.slots i (NativeWarmCharges.choose (s.master.slots.get i) .detach).1).get j=some e at seen
    rw [NativeDonorBank.read_set] at seen
    by_cases eq : j=i
    · subst j
      rw [ite_eq_left rfl] at seen
      cases old : s.master.slots.get i <;> simp [old,NativeWarmCharges.choose] at seen
    · change NativeSoftBodyPriorityUpdates.Least ((NativeDonorBank.set s.world.donors.bins i _).get j) e.minimum
      rw [NativeDonorBank.read_set,ite_eq_right eq]
      exact matched j e (by simpa only [ite_eq_right eq] using seen)

end UndirectedSSSP.NativeSoftBodyFusedDonor
