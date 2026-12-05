import NativeSoftBodyFusedLayout

/-! Add the charges of actual sparse donor and master operations.
Transfers are counted from the growth of the real owner histories;
the routed cohort entropy telescopes over arbitrary interleavings. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedLedger
open NativeSoftBodyFusedDonor (State Good Synced potential)
open NativeSoftBodyFusedLayout (Layout)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeSoftBodyFusedRoster (Directory)
open NativeBodyDonors (treeCharge)
open NativeBankAdmissions (mass)
open NativeWarmCharges (unit)
open NativeOwnerLedger (Hook execute)
open NativeWarmPaths (Spine)
open NativeCutTable (Face)
open MarkTree (Site)

structure Bill where
  work : Nat := 0
  offers : Nat := 0
  openings : Nat := 0
  installs : Nat := 0
  probes : Nat := 0
  released : Nat := 0
  restored : Nat := 0

def Bill.add (a b : Bill) : Bill :=
  ⟨a.work+b.work,a.offers+b.offers,a.openings+b.openings,a.installs+b.installs,
    a.probes+b.probes,a.released+b.released,a.restored+b.restored⟩

def Bill.allow (m : Nat) (a : Bill) := 138*a.offers+32*a.openings+47*a.probes+unit m*(3*a.installs)+8*a.released

theorem plus (m : Nat) (a b : Bill) : (a.add b).allow m=a.allow m+b.allow m := by
  simp only [Bill.add,Bill.allow,Nat.mul_add];omega

structure Sound (rows : Vector GroupRow m) (s : State n m) : Prop where
  good : Good s
  synced : Synced s
  layout : Layout rows s.master

structure Receipt (s t : State n m) (bill : Bill) : Prop where
  routes : ∃hs : List (Hook n),t.world.routes=execute s.world.routes hs
  mass : mass t.world.routes=mass s.world.routes+bill.released
  paid : bill.work+potential t+771*bill.restored+1294*treeCharge s.world≤potential s+bill.allow m+1294*treeCharge t.world

theorem idle (s : State n m) : Receipt s s {} := ⟨⟨[],rfl⟩,by simp,by simp [Bill.allow]⟩

theorem compose (a : Receipt s t c) (b : Receipt t u d) : Receipt s u (c.add d) := by
  obtain ⟨hs,first⟩ := a.routes
  obtain ⟨ks,last⟩ := b.routes
  refine ⟨⟨hs++ks,?_⟩,?_,?_⟩
  · rw [last,first];exact (List.foldl_append ..).symm
  · rw [b.mass,a.mass];simp [Bill.add,Nat.add_assoc]
  · have x := a.paid;have y := b.paid
    rw [plus];simp only [Bill.add,Nat.mul_add];omega

private theorem same {s t : State n m} (unchanged : t.world.routes=s.world.routes) (c : Bill) (no : c.released=0)
    (noRestore : c.restored=0) (bound : c.work+potential t≤potential s+c.allow m) : Receipt s t c := by
  refine ⟨⟨[],unchanged⟩,by rw [unchanged,no,Nat.add_zero],?_⟩
  have counted : treeCharge t.world=treeCharge s.world := by unfold treeCharge;rw [unchanged]
  rw [noRestore,Nat.mul_zero,Nat.add_zero,counted]
  exact Nat.add_le_add_right bound _

private theorem attach_route (s : State n m) (i : Fin m) (x : Fin n) (key : ℝ) :
    (NativeSoftBodyFusedIntake.attach s i x key).state.world.routes=s.world.routes := by
  unfold NativeSoftBodyFusedIntake.attach;split <;> rfl

theorem offer (d : Directory n m) (s : State n m) (ok : Sound d.rows s) (x : Fin n) (key : ℝ) :
    let out := NativeSoftBodyFusedRoster.submit d s x key
    Sound d.rows out.state ∧ Receipt s out.state {work:=out.work,offers:=1} := by
  let out := NativeSoftBodyFusedRoster.submit d s x key
  obtain ⟨g,sync,paid⟩ := NativeSoftBodyFusedRoster.submitted d s ok.good ok.synced x key
  refine ⟨⟨g,sync,NativeSoftBodyFusedLayout.submitted d s ok.layout x key⟩,same ?_ _ rfl rfl ?_⟩
  · unfold NativeSoftBodyFusedRoster.submit;dsimp only
    split
    · rfl
    · split
      · rfl
      · exact attach_route ..
  · simpa only [Bill.allow,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using paid

theorem opening (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (ok : Sound rows s) (i : Fin m) :
    let out := NativeSoftBodyFusedIntake.install owners headers rows s i
    Sound rows out.state ∧ Receipt s out.state {work:=out.work,openings:=1,installs:=out.installs} := by
  obtain ⟨g,sync,paid⟩ := NativeSoftBodyFusedIntake.installed owners headers rows s ok.good ok.synced i
  refine ⟨⟨g,sync,NativeSoftBodyFusedLayout.install owners headers rows s ok.layout i⟩,same ?_ _ rfl rfl ?_⟩
  · unfold NativeSoftBodyFusedIntake.install;dsimp only
    split
    · split <;> rfl
    · rfl
  · simpa only [Bill.allow,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero,Nat.add_assoc] using paid

theorem depth (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face)
    (whereAt : Nat) (page : NativeSoftBodyFusedDonor.Page n m) (s : State n m) (good : Good s) (d : NativeWarmHook.Decision m) :
    let out := NativeSoftBodyFusedDonor.apply compare src dir data whereAt page s d
    mass out.state.world.routes=mass s.world.routes+out.released := by
  cases d with
  | stop | update => rfl
  | release i cut =>
    let bin := s.world.donors.bins.get i
    let ready := fun t => (bin.donor.key.get t).any (NativeSoftBodyFusedDonor.fine compare src dir data whereAt (page.slots.get t))
    exact (NativeBodyDonors.step_checked s.world good.world (.occurrence i cut.endpoint cut.closed [] (page.ranges.get i) ready)).depth

theorem closed (tree : MarkTree.Tree ℝ) (ticket : Fin n → Site tree) (base m : Nat) (result : State n m) (bill : Bill)
    (paid : Receipt (NativeSoftBodyFusedIntake.initial tree ticket base m) result bill) :
    let levels := (NativePassiveDeltas.leaves tree).log2+1
    bill.released≤n*levels ∧
    bill.work+771*bill.restored≤138*bill.offers+32*bill.openings+47*bill.probes+unit m*(3*bill.installs)+
      8*(n*levels)+1294*(n*(n.log2+4*levels)) := by
  let idx := NativeCutPatches.index tree
  let start := NativeSoftBodyFusedIntake.initial tree ticket base m
  obtain ⟨hooks,history⟩ := paid.routes
  have volume := NativeBankAdmissions.mass_bounded idx ticket base hooks
  have entropy := NativeOwnerLedger.routed_budget idx ticket 0 base hooks (Finset.univ : Finset (Fin n))
  change result.world.routes=execute (NativeOwnerLedger.seed idx ticket 0 base) hooks at history
  rw [←history] at entropy volume
  have initial : mass start.world.routes=0 := by
    have seed (x : Fin n) : start.world.routes.get x=⟨NativeWarmPaths.lightChildren idx (ticket x) base,[],0,false⟩ := Vector.getElem_ofFn x.isLt
    simp [mass,seed]
  have zero : ∀j,HandledHeap.potential (HandledHeap.empty j)=0 := by
    intro j;apply Finset.sum_eq_zero;intro x _
    change (if (HandledHeap.empty j).live.get x then (_:Nat) else 0)=0
    simp [HandledHeap.empty,Vector.get]
  have low : potential start=0 := by
    simp [start,NativeSoftBodyFusedIntake.initial,potential,NativeBodyDonors.initial,NativeDonorBank.potential,NativeDonorBank.empty,
      NativeWarmCharges.energy,NativeWarmCharges.empty,NativeWarmCharges.balance,NativeWarmCharges.reserve,
      HandledHeap.blank,HeapDeleteCost.workPotential,zero,Vector.get]
  have sized := paid.mass
  change mass result.world.routes=mass start.world.routes+bill.released at sized
  rw [initial,Nat.zero_add] at sized
  have cost := paid.paid
  change _≤potential start+bill.allow m+1294*treeCharge result.world at cost
  rw [low,Nat.zero_add] at cost
  simp only [Finset.card_univ,Fintype.card_fin] at entropy
  change treeCharge result.world≤_ at entropy
  exact ⟨sized ▸ volume,by unfold Bill.allow at cost;omega⟩

end UndirectedSSSP.NativeSoftBodyFusedLedger
