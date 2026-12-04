import NativeCoarseNames
import NativeBoughtForest

/-! Execute the short-ratio attachment for every coarse radius on the
positive source quotient. The small exceptional arm uses its purchased
host slot, the large arm reads its tagged maximum, and the middle range
points directly to the physical old price. Include the fine lift roots
and inherited old forest in one linear startup account. -/
noncomputable section
namespace UndirectedSSSP.NativeRadialStarts
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (prepared geometry positive)
open NativeRadialCompiler (parameters referenceGraph)
open ReferenceDetours (Host)
open ReferenceCorridors (EdgeId)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "O" => referenceGraph q
local notation "rad" => ReferenceGateRadii.radius (O)
local notation "old" => NativeCoarseNames.old (O)
local notation "hardHost" => Host (O)
local notation "K" => (P).block
local notation "prices" => NativeBoughtForest.roots q
set_option maxHeartbeats 1200000

theorem spokes : NativeCoarseNames.Spokes (O) := fun x =>
  (HostReference.nearest_old (G) (P).guard _ x).1

theorem terminals : (NativeCoarseNames.terminals (O)).card≤(O).selection.pivots.length+(1+N/K) := by
  let site := HostReference.site (O).reference.index
  let Q := Finset.univ.filter (fun v : Fin N => OriginalMarks.selected (prepared q (P)) v=true)
  let pivots := (O).selection.pivots.toFinset
  have real (a : hardHost) (listed : a∈NativeCoarseNames.terminals (O)) : site a∈pivots∪Q := by
    rcases (Finset.mem_filter.mp listed).2 with h|h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr ((ReferenceCorridors.pivot_at _ a).mp h))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have marks : Q.card≤1+N/K := by
    have count := (prepared q (P)).pick.count
    rw [AutomaticMarkedMST.shape_size] at count
    apply le_trans _ count
    apply Finset.card_le_card
    intro y here
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp here).2⟩
  exact (Finset.card_le_card_of_injOn site real (O).reference.index.unique.injOn).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (List.toFinset_card_le _) marks))

theorem high_count : (NativeCoarseNames.names (O)).length≤(O).selection.pivots.length+N/K := by
  have aux := NativeCoarseNames.count (O) (spokes q)
  have size := terminals q
  calc
    _ ≤ _ := aux
    _ ≤ ((O).selection.pivots.length+(1+N/K))-1 := Nat.sub_le_sub_right size 1
    _ = (O).selection.pivots.length+N/K := by rw [Nat.add_comm 1 (N/K),←Nat.add_assoc,Nat.add_sub_cancel]

theorem recorded_radius {x : hardHost} {item : ReferenceOwners.Item (O)}
    (read : (ReferenceOwners.recover (O)).get x=some item) : item.radius=rad x := by
  obtain ⟨v,rows,_,arm⟩ := ReferenceGateRadii.recorded (O) x
  obtain ⟨v',rows',second⟩ := ReferenceOwners.recovered_paid_route (O) read
  have owner := ReferenceRadialArms.recovery_owner (O) read
  change ReferenceGateRadii.owner (O) x=_ at owner
  rw [←owner] at second
  have le {a : hardHost} {vs vs' xs xs' r r'} (first : ReferenceOwners.PaidRoute (O) a x vs xs r)
      (last : ReferenceOwners.PaidRoute (O) a x vs' xs' r') : r≤r' :=
    ReferenceOwnerRadii.route_minimax (O) first (ReferenceOwnerRadii.route_ids last)
      (fun _ h => ReferenceRadialArms.route_edges_paid (O) last h) (ReferenceOwnerRadii.route_walk last)
  exact (le second arm).antisymm (le arm second)

theorem low_purchase {x : hardHost} (pos : 0<rad x) (low : (2*K:Nat)*rad x<old x) :
    ∃r∈ReferenceWideRoots.purchases (O),r.host=x ∧ r.price=rad x := by
  obtain ⟨item,read⟩ := ReferenceOwnerCoverage.complete (O) x
  have eq := recorded_radius q read
  let r : ReferenceWideRoots.Purchase (O) := ⟨x,item.arm.owner,item.radius⟩
  refine ⟨r,List.mem_filterMap.mpr ⟨x,List.mem_finRange _,?_⟩,rfl,eq⟩
  simp only [ReferenceWideRoots.candidate,read,Option.bind_some]
  have wanted : 0<item.radius ∧ (2*K:Nat)*item.radius<old x := eq.symm ▸ And.intro pos low
  rw [ite_eq_left wanted]

inductive Address (q : mask.Quotient) where
  | inherited (v : Host (referenceGraph q))
  | exceptional (v : Host (referenceGraph q))
  | maximum (i : EdgeId (referenceGraph q))

def value : Address q → ℝ≥0
  | .inherited v => old v
  | .exceptional v => rad v
  | .maximum i => ((HostReferencePairs.reduce (O).reference.edges).get i).weight

/-- The only comparisons per host are the three range tests and table
lookups. The rare host and maximum row use separate integer address spaces. -/
def assignments : Vector (Option (Address q)) (O).reference.index.size :=
  let rs := ReferenceRadialArms.prices (O)
  let high := NativeOwnerMaxima.maxima (O)
  Vector.ofFn (fun x =>
    let r := (rs.get x).radius
    let u := old x
    if r=0 then none else if u<r then (high.get x).map Address.maximum
    else if (2*K:Nat)*r<u then some (.exceptional x) else some (.inherited x))

def Funded : Address q → Prop
  | .inherited v => HostReference.site (O).reference.index v∈Discovery.sites (NativeBoughtForest.trace q).records
  | .exceptional v => ∃r∈ReferenceWideRoots.purchases (O),r.host=v ∧ r.price=rad v
  | .maximum i => i∈NativeCoarseNames.names (O)

theorem attached (x : hardHost) (pos : 0<rad x) :
    ∃a,(assignments q).get x=some a ∧ Funded q a ∧
      rad x≤value q a ∧ value q a≤(2*K:Nat)*rad x := by
  have inspect : (assignments q).get x=_ := Vector.getElem_ofFn x.isLt
  change (assignments q).get x=(if rad x=0 then none else if old x<rad x then
    ((NativeOwnerMaxima.maxima (O)).get x).map Address.maximum else if (2*K:Nat)*rad x<old x then some (.exceptional x) else some (.inherited x)) at inspect
  have kpos := (P).blockPositive
  have one : (1:ℝ≥0)≤(2*K:Nat) := by exact_mod_cast show 1≤2*K by omega
  have cap := le_mul_of_one_le_left (zero_le : 0≤rad x) one
  rw [ite_eq_right pos.ne'] at inspect
  by_cases high : old x<rad x
  · obtain ⟨i,named,atI,weight,_⟩ := NativeCoarseNames.identified (O) (spokes q) high
    have hit : value q (.maximum i)=rad x := weight
    refine ⟨.maximum i,?_,named,hit.ge,hit.le.trans cap⟩
    rw [inspect,ite_eq_left high,atI]; rfl
  · rw [ite_eq_right high] at inspect
    by_cases low : (2*K:Nat)*rad x<old x
    · exact ⟨.exceptional x,inspect.trans (ite_eq_left low),low_purchase q pos low,le_rfl,cap⟩
    · refine ⟨.inherited x,inspect.trans (ite_eq_right low),?_,le_of_not_gt high,le_of_not_gt low⟩
      exact NativeBoughtForest.visited q _ (HostReference.site_hard _ x) (pos.trans_le (le_of_not_gt high))

def liftCount := (ReferenceFinePhysical.index (O) (NativeRadialCompiler.radial N).eta (positive q) K (P).blockPositive).size

def independent := (prices).length+(ReferenceWideRoots.purchases (O)).length+(NativeCoarseNames.names (O)).length+liftCount q

private theorem block_cap (n : Nat) : Accounting.blockSize n ≤ ReferencePivots.cap n := by
  let b := Accounting.bits (n+2)
  have two : 2≤b := LocalCosts.bits_mono (show 2≤n+2 by omega)
  have t : Accounting.T n≤b := (Accounting.bits_le (Accounting.iter_pos 2 n)).trans (Accounting.bits_le (Accounting.iter_pos 1 n))
  exact (Accounting.block_bounds n).2.trans ((Nat.mul_le_mul_left 2 t).trans
    ((Nat.mul_le_mul_right b two).trans ((pow_two b).symm.le.trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 2≤64)))))

theorem startup : independent q*K≤700*(N+2) := by
  let p := (O).selection.pivots.length
  let k := K
  let cap := ReferencePivots.cap N
  have oldCost : (prices).length*k≤4*N+4 := Accounting.root_charge N _ (NativeBoughtForest.paid q)
  have lowCost := ReferenceWideRoots.paper_exception_charge (O) rfl
  change (ReferenceWideRoots.purchases (O)).length*k≤561*(N+2) at lowCost
  have ksize : k≤2*(N+2) := (Accounting.block_bounds N).2.trans (Nat.mul_le_mul_left 2 (Accounting.iter_le 3 N))
  have kcap : k≤cap := block_cap N
  have large : (N/cap)*k≤N := (Nat.mul_le_mul_left _ kcap).trans (Nat.div_mul_le_self _ _)
  have pivot : p*k≤51*(N+2) := by
    have upfront := Nat.mul_le_mul_right k (O).pivot_bound
    change p*k≤17*(1+N/cap)*k at upfront
    calc
      p*k ≤ 17*(k+(N/cap)*k) := upfront.trans_eq (by ring)
      _ ≤ _ := by omega
  have heavy := Nat.mul_le_mul_right k (high_count q)
  change (NativeCoarseNames.names (O)).length*k≤(p+N/k)*k at heavy
  have lifts := Nat.mul_le_mul_right k (ReferenceFineScales.dense_count (O) (NativeRadialCompiler.radial N).eta (positive q) k (P).blockPositive)
  change liftCount q*k≤(1+(N+1)/k+p)*k at lifts
  rw [Nat.add_mul] at heavy
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at lifts
  have quotient := Nat.div_mul_le_self N k
  have more := Nat.div_mul_le_self (N+1) k
  change ((prices).length+(ReferenceWideRoots.purchases (O)).length+(NativeCoarseNames.names (O)).length+liftCount q)*k≤_
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end UndirectedSSSP.NativeRadialStarts
