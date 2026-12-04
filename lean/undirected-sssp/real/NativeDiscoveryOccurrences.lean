import NativeDiscoveryVolume
import NativeDiscoveryOrder

/-! Every numeric arc is identified with the original retained
occurrence at its two installed child addresses. All such sparse
arcs at a parent are represented. Hence the actual numerical
finish order respects every retained arc, even for parallel rows. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryOccurrences
open scoped NNReal BigOperators
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeMergeHierarchy (Link Acyclic)
open NativeSCCDFS (Edge)
open NativeDiscoveryDirectory (Cache outgoing roots run payload)
open NativePricedDiscovery (Arc ids)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "idx" => cache.ready.idx
local notation "pre" => (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "execute" => run rs embed height planning price fee cache
local notation "raw" => NativeSharedPlanning.Retained rs embed height planning
local notation "graph" => NativeSparseGroupGraph.graph rs embed height planning
local notation "adj" => NativeCheapSiblingOrder.indexed graph false
variable (p : Parent rs)
local notation "kid" => ((idx).kids p).get
local notation "d" => ((idx).data.get p).size

def Match (a : raw) (i : Fin d) (e : Arc d (Fin n)) := a.val.tail=kid i ∧ a.val.head=kid e.target ∧
  e.tail=embed (planning.get a.val.id).tail ∧ e.head=embed (planning.get a.val.id).head ∧ e.price=price a.val.id

theorem matched (i : Fin d) (e : Arc d (Fin n)) (used : e∈((rows p).get i)) :
    ∃a : raw,Match rs embed height planning price fee cache p a i e := by
  unfold outgoing at used
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt] at used
  obtain ⟨a,inA,made⟩ := List.mem_filterMap.mp used
  rw [cache.ready.retained,NativeSharedPlanning.route_at] at inA
  obtain ⟨j,seen,rfl⟩ := Option.map_eq_some_iff.mp made
  refine ⟨a,NativeGroupProjection.address_injective rs (of_decide_eq_true (List.mem_filter.mp inA).2),
    (NativeRosterFinish.lookup_at rs idx p _ j).mp seen,?_,?_,?_⟩ <;> rw [cache.tagged a.val.id]



theorem emitted (full : (pre).Perm (List.finRange n)) (a : raw) (i j : Fin d) (src : a.val.tail=kid i) (dst : a.val.head=kid j) :
    ∃e∈((rows p).get i),e.target=j := by
  have was : a∈cache.ready.edges.get (address rs (kid i)) := by
    rw [cache.ready.retained,NativeSharedPlanning.route_at]
    let x := NativeFinishSelected.tail rs embed planning a.val
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,full.mem_iff.mpr (List.mem_finRange _),?_⟩,by simp [src]⟩
    exact (NativeSharedPlanning.occurrence rs embed height planning cache.ready.data x a).mpr rfl
  have found := (NativeRosterFinish.lookup_at rs idx p _ j).mpr dst
  let x := cache.place a.val.id
  let e : Arc d (Fin n) := ⟨x.1,j,x.2.1,x.2.2⟩
  refine ⟨e,?_,rfl⟩
  unfold outgoing
  rw [show (Vector.ofFn _).get i=_ from Vector.getElem_ofFn i.isLt]
  exact List.mem_filterMap.mpr ⟨a,was,by simp [payload,found,e,x]⟩

theorem adjacency (full : (pre).Perm (List.finRange n)) (i j : Fin d) : Edge (ids (rows p)) i j ↔ Edge adj (address rs (kid i)) (address rs (kid j)) := by
  rw [NativeCheapSiblingOrder.indexed_exact]
  change j∈(ids (rows p)).get i ↔ _
  rw [NativePricedDiscovery.ids_at]
  constructor
  · rintro hit
    obtain ⟨e,listed,rfl⟩ := List.mem_map.mp hit
    obtain ⟨a,from_,to_,_⟩ := matched rs embed height planning price fee cache p i e listed
    exact ⟨NativeSparseGroupGraph.cheap rs planning a.val,List.mem_map.mpr ⟨a.val,a.property,rfl⟩,
      congrArg (address rs) from_,congrArg (address rs) to_⟩
  · rintro ⟨r,listed,x,y⟩
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp listed
    exact List.mem_map.mpr (emitted rs embed height planning price fee cache p full ⟨a,mem⟩ i j
      (NativeGroupProjection.address_injective rs x) (NativeGroupProjection.address_injective rs y))

theorem dag (full : (pre).Perm (List.finRange n)) (global_ : Acyclic adj) : Acyclic (ids (rows p)) := by
  have dir := adjacency rs embed height planning price fee cache p full
  intro a b edge back
  apply global_ _ _ ((dir a b).mp edge)
  clear edge
  induction back with
  | nil => exact .nil _
  | cons arc _ ih => exact .cons ((dir _ _).mp arc) ih

theorem legal (full : (pre).Perm (List.finRange n)) (global_ : Acyclic adj) (start : Fin n) :
    let seq := (execute p start).marks.map Prod.fst
    seq.Perm (List.finRange d) ∧ seq.Pairwise (fun a b => ¬Edge adj (address rs (kid b)) (address rs (kid a))) := by
  have amount := NativeDiscoveryVolume.seed_count rs embed height planning price fee cache full p
  have all (i : Fin d) : i∈(seed p).map Arc.target := by
    rw [NativeDiscoveryDirectory.seeds,cache.ready.located,NativeRootDispatch.read_at]
    exact List.mem_flatMap.mpr ⟨_,full.mem_iff.mpr (List.mem_finRange _),List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true rfl⟩⟩
  have good := NativeDiscoveryOrder.legal (rows p) cache.dist start (seed p) (by omega) all (dag rs embed height planning price fee cache p full global_)
  exact ⟨good.1,good.2.imp (fun bad arc => bad ((adjacency rs embed height planning price fee cache p full _ _).mpr arc))⟩

end UndirectedSSSP.NativeDiscoveryOccurrences
