import NativeAssignedPocketPositions

/-! Sum the actual batch-priced packet groups by their native physical addresses. The complete atom contribution is linear in the input. Every remaining nonzero group has a genuine exterior fork. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAtomPacketBudget
open scoped NNReal BigOperators
open NativeAdjacentBoundaries (edges)
open NativeAssignedAnchorShortcuts (dated)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open AffordablePlacement (Container)
open MarkTree (Site)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "page" => NativeAssignedInertAnchors.expanded q P D δ seed good δ.coe_nonneg large η micro np
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "treeAt" => (Y).trees


open NativeSoftBodyPacketSites (Packet container tick)
open NativePhysicalReserveTable (embed subtree)
open NativeReserveMetricBounds (names span)
open NativeGraftPacketHosts (host)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeCertificateRestrictions (Node)
open NativeGraftInnerSources (Shape old)
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _=>0) (fun _=>0)
local notation "frames" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "road" => fun a b=>(NativeAssignedBatchRoads.reference out eps C cp a b).amount
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "empty" => ([] : List (Offer G pts))
local notation "oldRoad" => fun a b=>(adjacent base (buckets empty) a b).amount
local notation "traverse" => NativeAssignedPromotedSourceBills.traversal out eps C cp δ seed good δ.coe_nonneg large η micro
local notation "state" => NativeGraftCombinedRoster.state (NativeGraftPhysicalRouter.canonical q limit ε)
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q (out.forest eps) clocks fit (D).shapes (D).positive

open NativeMixedFrameBoundaries (packetCost packets bridges)
open NativeGraftPacketHosts (host)
local notation "targets" => NativeAssignedPromotedOwners.Owns q P D δ seed good δ.coe_nonneg large η
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "ports" => NativeAssignedZoneBudget.ports bank C cp
local notation "K" => {k // k∈ports}
local notation "price" => fun k : K => NativeAssignedAtomReceipts.price (NativeAssignedZoneBudget.issue bank C cp eps k)
local notation "owners" => NativeAssignedOwnedProgram.owners
abbrev Owner := (i : Fin f.roots.size) × {c // c∈owners ((D).trees i.val)}
local notation "O" => Owner out eps C cp

def amount (u : O) : ℝ :=
    ((NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η u.1 u.2.val).map
      (packetCost road (frames u.1.val) (page u.1))).sum
local notation "due" => amount out eps C cp δ η
local notation "atPort" => NativeAssignedAtomPacketRates.Located out eps C cp

theorem unique (u v : O) (k : K) (first : atPort u.1 u.2.val k) (last : atPort v.1 v.2.val k) : u=v := by
  obtain ⟨i,c⟩ := u
  obtain ⟨j,d⟩ := v
  obtain ⟨x,hx,pathC⟩ := first
  obtain ⟨y,hy,pathD⟩ := last
  obtain rfl := NativeAssignedPocketPositions.root f x y (hx.trans hy.symm)
  obtain rfl := NativeAssignedPocketPositions.site f i x y (hx.trans hy.symm)
  have eq := NativeAssignedAtomClassOrigins.path_injective _ (pathC.trans pathD.symm)
  exact congrArg (Sigma.mk i) (Subtype.ext eq)

def claim (u : O) : Option K := by
  classical
  exact if exists_ : ∃k : K,atPort u.1 u.2.val k ∧ due u≤4*price k then some (Classical.choose exists_) else none
local notation "ticket" => claim out eps C cp δ η

theorem recorded (u : O) (k : K) (seen : ticket u=some k) : atPort u.1 u.2.val k ∧ due u≤4*price k := by
  classical
  unfold claim at seen
  split at seen
  next found =>
    cases Option.some.inj seen
    exact Classical.choose_spec found
  next => contradiction

theorem outer (u : O) (absent : ticket u=none) :
    due u=0 ∨ NativeAssignedAtomPacketRates.Outer out eps C cp u.1 u.2.val := by
  rcases NativeAssignedAtomPacketRates.actual out eps C cp δ η u.1 u.2.val
    ((NativeAssignedOwnedProgram.in_owners _).mp u.2.property) with cheap|external|⟨k,hk,paid⟩
  · exact .inl cheap
  · exact .inr external
  · have found : ∃z : K,atPort u.1 u.2.val z ∧ due u≤4*price z := ⟨k,hk,paid⟩
    simp only [claim,dite_eq_left found] at absent

def remainder (u : O) : ℝ := if (ticket u).isSome then 0 else due u
def exterior := ∑u : O,remainder out eps C cp δ η u

theorem measured : ((pool).map (NativeAssignedExpandedOwnerBills.packetsAt out eps C cp δ η)).sum=
    ∑u : O,due u := by
  classical
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [NativeAssignedExpandedOwnerBills.owners]
  exact (Finset.sum_coe_sort (owners ((D).trees i.val))
    (fun c=>((NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i c).map
      (packetCost road (frames i.val) (page i))).sum)).symm

theorem recouped : (∑u : O,due u)≤4*NativeAssignedZoneBudget.total bank C cp eps+exterior out eps C cp δ η := by
  classical
  let value (u : O) (k : K) := if ticket u=some k then price k else 0
  have one (k : K) : (∑u : O,value u k)≤price k := by
    by_cases active : ∃u : O,ticket u=some k
    · obtain ⟨u,issued⟩ := active
      rw [Finset.sum_eq_single u]
      · simp [value,issued]
      · intro v _ other
        apply if_neg
        exact fun h=>other (unique out eps C cp v u k (recorded out eps C cp δ η v k h).1
          (recorded out eps C cp δ η u k issued).1)
      · simp
    · have never (u : O) : ticket u≠some k := fun h=>active ⟨u,h⟩
      simp only [value,ite_eq_right (never _),Finset.sum_const_zero]
      exact (NativeAssignedAtomReceipts.actual bank C cp eps _ (NativeAssignedZoneBudget.recorded bank C cp eps k).1).2.2
  have every (u : O) : due u≤4*(∑k : K,value u k)+remainder out eps C cp δ η u := by
    cases read : ticket u with
    | none => simp [value,read,remainder]
    | some k =>
      have serial : (∑j : K,value u j)=price k := by
        rw [Finset.sum_eq_single k]
        · simp [value,read]
        · intro j _ ne
          simp only [value,read,Option.some.injEq,ite_eq_right (Ne.symm ne)]
        · simp
      simp only [serial,remainder,read,Option.isSome_some,ite_true,add_zero]
      exact (recorded out eps C cp δ η u k read).2
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>every u)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm (f:=value)] at total
  exact total.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun k _=>one k)) (by norm_num : (0:ℝ)≤4)) _)

theorem input : (ε:ℝ)*((NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)-
    ((pool).map (NativeAssignedExpandedOwnerBills.roads out eps C cp δ η)).sum-exterior out eps C cp δ η)≤
    691440*(q.addresses.size:ℝ) := by
  have decomp := NativeAssignedExpandedOwnerBills.actual out eps C cp δ η
  rw [measured out eps C cp δ η] at decomp
  have allocation := recouped out eps C cp δ η
  have packet : (NativeAssignedIndexedAnchorRoads.total out eps C cp δ η:ℝ)-
      ((pool).map (NativeAssignedExpandedOwnerBills.roads out eps C cp δ η)).sum-exterior out eps C cp δ η≤
      4*NativeAssignedZoneBudget.total bank C cp eps := by linarith only [decomp,allocation]
  have paid := mul_le_mul_of_nonneg_left packet ε.coe_nonneg
  have stock := NativeAssignedZoneBudget.input bank C cp eps
  linarith only [paid,stock]

end UndirectedSSSP.NativeAssignedAtomPacketBudget
