import NativeDiscoveryTailLists

/-! Bound the actual closed sweep of every materialized child row and
of the root-start list by four times its own certificate mass. The
return quote is paid even when a child is entered away from its
first source tail. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryLocalBills
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativePricedDiscovery (Arc)
open NativeDiscoveryDirectory (Cache outgoing roots)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "state" => NativeIntegerRouting.state rs
local notation "good" => NativeIntegerRouting.good rs
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "dist" => NativeCertificateMetricCache.query state good fee
local notation "bill" => NativeDiscoveryMetric.pathBill
local notation "travel" => NativeDiscoveryTravel.travel

def mass (t : Tree n I Nat) := (t.links.map fee).sum

theorem real_mass (t : Tree n I Nat) : (mass fee t:ℝ)=(t.links.map (fun e => (fee e:ℝ))).sum := by
  unfold mass
  induction t.links with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,NNReal.coe_add,ih]

theorem root (a : Member rs) : ∃r t,(state).trees.get r=some t ∧ ∃u : Node t,u.tree=a.val.tree := by
  obtain ⟨t,stored,inside⟩ := List.mem_flatMap.mp (NativeGroupKeys.at_cut rs a)
  obtain ⟨r,read⟩ := (NativeMergeHierarchy.mem_forest _ _).mp stored
  exact ⟨r,t,read,NativeCertificateOrder.cut_node _ t _ inside⟩

theorem sweep {d : Nat} (a : Member rs) (start : Fin n) (xs : List (Arc d (Fin n))) (base : start∈a.val.tree.leaves)
    (closed : ∀q∈xs,q.tail∈a.val.tree.leaves) (within : bill cache.dist (xs.map Arc.tail)≤2*mass fee a.val.tree) :
    travel cache.dist start start xs≤4*mass fee a.val.tree := by
  obtain ⟨r,t,read,u,eq⟩ := root rs a
  have diameter (x y : Fin n) (hx : x∈a.val.tree.leaves) (hy : y∈a.val.tree.leaves) : cache.dist x y≤mass fee a.val.tree := by
    rw [cache.metric,←eq]
    have bound := NativeDiscoveryMetric.diameter state good fee r t read u x y (eq.symm ▸ hx) (eq.symm ▸ hy)
    exact NNReal.coe_le_coe.mp (bound.trans_eq (real_mass fee _).symm)
  have self : cache.dist start start=0 := by
    rw [cache.metric,NativeDiscoveryMetric.correct,NativeTreeMetricIndex.self]
  apply (NativeDiscoveryMetric.sweep cache.dist _ start xs self (fun q h => diameter _ _ base (closed q h))
    (fun q h => diameter _ _ (closed q h) base)).trans
  calc
    _ ≤ mass fee a.val.tree+2*mass fee a.val.tree+mass fee a.val.tree := add_le_add (add_le_add le_rfl within) le_rfl
    _ = _ := by ring

theorem within {X : Type*} (a : Member rs) (r : Fin n) (t : Tree n I Nat) (read : (state).trees.get r=some t)
    (u : Node t) (eq : u.tree=a.val.tree) (site : X→Fin n) (seen : List X) (keep : X→Bool) :
    bill cache.dist ((NativeCertificateCachedBills.selected state t site seen keep u).map site)≤2*mass fee a.val.tree := by
  rw [cache.metric,←eq]
  have bound := NativeDiscoveryMetric.price state good fee r t read u site seen keep
  rw [←real_mass] at bound
  exact_mod_cast bound

variable (p : Parent rs)
local notation "kid" => ((idx).kids p).get
local notation "d" => ((idx).data.get p).size

theorem children (i : Fin d) (start : Fin n) (base : start∈(kid i).val.tree.leaves) :
    travel cache.dist start start ((rows p).get i)≤4*mass fee (kid i).val.tree := by
  apply sweep rs embed height planning price fee cache (kid i) start _ base
  · intro q used
    obtain ⟨a,from_,_,left,_,_⟩ := NativeDiscoveryOccurrences.matched rs embed height planning price fee cache p i q used
    rw [left,←from_]
    exact (NativeSparseGroupGraph.retained rs embed height planning a.val a.property).2.2.2.1
  · obtain ⟨r,t,read,u,eq⟩ := root rs (kid i)
    rw [NativeDiscoveryTailLists.children rs embed height planning price fee cache p i t u eq]
    exact within rs embed height planning price fee cache _ r t read u eq _ _ _

omit p in
theorem launches (a : Member rs) (l r : Tree n I Nat) (e : Link n I Nat) (read : a.val.tree=.join l e r)
    (start : Fin n) (inside : start∈a.val.tree.leaves) :
    travel cache.dist start start (seed (address rs a))≤4*mass fee a.val.tree := by
  let p := address rs a
  let D_ := NativeRosterFinish.directory rs idx a l r e read
  let f := NativeDiscoveryTailLists.first rs embed height planning price fee cache p
  have first (i : Fin ((idx).data.get p).size) : f i∈a.val.tree.leaves := by
    apply (D_.children i).subset
    rw [D_.child_tree]
    exact (NativeCertificateOrder.start _).property
  apply sweep rs embed height planning price fee cache a start _ inside
  · intro q used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    change cache.label ⟨p,i⟩∈a.val.tree.leaves
    rw [cache.names]
    exact first i
  · obtain ⟨h,t,stored,u,eq⟩ := root rs a
    have atU (i) : f i∈u.tree.leaves := eq.symm ▸ first i
    rw [NativeDiscoveryTailLists.starts rs embed height planning price fee cache p t u atU]
    exact within rs embed height planning price fee cache _ h t stored u eq _ _ _

end UndirectedSSSP.NativeDiscoveryLocalBills
