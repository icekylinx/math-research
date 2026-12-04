import NativeDiscoveryLocalBills

/-! Sum the actual child sweeps, both traversals of each fresh
planning arc, and the root sweep. The bound applies to the concrete
closing timestamp in the cached numerical search. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryPeriod
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeDiscoveryDirectory (Cache outgoing roots run)
open NativeDiscoveryLocalBills (mass)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "state" => NativeIntegerRouting.state rs
local notation "good" => NativeIntegerRouting.good rs
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "exec" => run rs embed height planning price fee cache

theorem cut (keep : Nat→Bool) (t : Tree n I Nat) :
    ((t.cutSubtrees keep).map (mass fee)).sum≤mass fee t := by
  induction t with
  | leaf => simp [mass,Tree.cutSubtrees,Tree.links]
  | join l e r il ir =>
    cases h : keep e.height with
    | true => simp [Tree.cutSubtrees,h]
    | false =>
      simp only [Tree.cutSubtrees,h,Bool.false_eq_true,ite_false,List.map_append,List.sum_append]
      apply (add_le_add il ir).trans
      simp [mass,Tree.links]

variable (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (saved : a.val.tree=.join l e r)
local notation "p" => address rs a
local notation "kids" => (idx).kids p
local notation "d" => ((idx).data.get p).size

include saved in
theorem child_mass : (∑i,mass fee ((kids).get i).val.tree)≤mass fee a.val.tree := by
  have eq := ((NativeRosterFinish.partition rs idx a l r e saved).map (mass fee)).sum_eq
  simp only [List.map_map,Function.comp_def] at eq
  have list : (List.finRange d).map (kids).get=(kids).toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,Vector.getElem_toList]
      rfl
  have array : ((kids).toList.map (fun m => mass fee m.val.tree)).sum=∑i,mass fee ((kids).get i).val.tree := by
    rw [←list,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    rfl
  exact array.symm.le.trans (eq.le.trans (cut fee _ _))

include saved in
theorem actual (Q : ℝ≥0) (cheap : ∀i q,q∈(rows p).get i → q.price≤Q) (base : Fin n) (start : base∈a.val.tree.leaves) :
    (exec p base).clock≤8*mass fee a.val.tree+2*Q*d := by
  let funds (i : Fin d) := 2*Q+4*mass fee ((kids).get i).val.tree
  have triangle (x y z : Fin n) : cache.dist x z≤cache.dist x y+cache.dist y z := by
    rw [cache.metric]
    exact NativeDiscoveryMetric.triangle state good fee x y z
  have built (i) (q) (seen : q∈(rows p).get i) : NativeDiscoveryTravel.Fits cache.dist (rows p) funds q := by
    obtain ⟨u,_,to_,_,right,_⟩ := NativeDiscoveryOccurrences.matched rs embed height planning price fee cache p i q seen
    have source : q.head∈((kids).get q.target).val.tree.leaves := by
      rw [right,←to_];exact (NativeSparseGroupGraph.retained rs embed height planning u.val u.property).2.2.2.2.1
    exact add_le_add (mul_le_mul_of_nonneg_left (cheap i q seen) zero_le)
      (NativeDiscoveryLocalBills.children rs embed height planning price fee cache p q.target q.head source)
  have seeds (q) (seen : q∈seed p) : NativeDiscoveryTravel.Fits cache.dist (rows p) funds q := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    have entry : cache.label ⟨p,i⟩∈((kids).get i).val.tree.leaves := by rw [cache.names];exact (NativeCertificateOrder.start _).property
    exact add_le_add (mul_le_mul_of_nonneg_left zero_le zero_le)
      (NativeDiscoveryLocalBills.children rs embed height planning price fee cache p i _ entry)
  have amount := NativeDiscoveryTravel.actual cache.dist (rows p) funds triangle built base (seed p) seeds
  have sum_ : (∑i,funds i)≤2*Q*d+4*mass fee a.val.tree := by
    simp only [funds,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
    rw [mul_comm (d:ℝ≥0)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (child_mass rs embed height planning price fee cache a l r e saved) zero_le)
  exact amount.trans ((add_le_add sum_ (NativeDiscoveryLocalBills.launches rs embed height planning price fee cache a l r e saved base start)).trans_eq (by ring))

end UndirectedSSSP.NativeDiscoveryPeriod
