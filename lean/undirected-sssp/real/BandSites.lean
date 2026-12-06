import DictionaryRun

/-! Only linearly many permanent contracted images occur across all bands.
Each endpoint of a request meets a forest edge in its own band window. -/
namespace UndirectedSSSP.BandSites
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (Incident)
open Bottleneck (Path)
variable {n m : Nat}

section Forest
variable {V W : Type*} [Fintype V] [DecidableEq V]

def components (f : V → V) := univ.image f

theorem images_merge (f : V → V) (x y : V) (diff : f x≠f y) :
    components (Kruskal.merge f x y)=(components f).erase (f y) := by
  ext z
  constructor
  · rintro mem
    obtain ⟨v,_,rfl⟩ := mem_image.mp mem
    by_cases h : f v=f y
    · simp [Kruskal.merge,h,diff,components]
    · simp [Kruskal.merge,h,components]
  · rintro mem
    obtain ⟨fresh,present⟩ := mem_erase.mp mem
    obtain ⟨v,_,rfl⟩ := mem_image.mp present
    exact mem_image.mpr ⟨v,mem_univ _,by simp [Kruskal.merge,fresh]⟩

theorem accept_count (s : Kruskal.State V W) (e : Kruskal.Edge V W) :
    (Kruskal.accept s e).kept.length+(components (Kruskal.accept s e).name).card=
      s.kept.length+(components s.name).card := by
  unfold Kruskal.accept
  split
  · rfl
  · rename_i h
    change (e::s.kept).length+(components (Kruskal.merge s.name e.x e.y)).card=_
    have present : s.name e.y∈components s.name := mem_image_of_mem _ (mem_univ _)
    have cnt := card_erase_add_one present
    rw [images_merge _ _ _ h,List.length_cons]
    omega

theorem scan_count (s : Kruskal.State V W) (es : List (Kruskal.Edge V W)) :
    (Kruskal.run s es).kept.length+(components (Kruskal.run s es).name).card=
      s.kept.length+(components s.name).card := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact (ih (Kruskal.accept s e)).trans (accept_count _ _)

end Forest

theorem tree_size (es : Edges n m) : (PermanentBands.handles es).length≤n := by
  let input := TruncatedPrim.input (PermanentBands.tagged es)
  have count := scan_count (V := Fin n) Kruskal.empty (Kruskal.ordered input)
  have init : (components (id : Fin n → Fin n)).card=n := by simp [components]
  change (Kruskal.run _ _).kept.length+_ = 0+(components id).card at count
  rw [init] at count
  simp only [PermanentBands.handles,List.length_map,PermanentBands.forest,Kruskal.forest]
  change (Kruskal.run _ (Kruskal.ordered input)).kept.length≤_
  omega

theorem crosses {V C : Type*} [DecidableEq C] {q : V→C} {step : V→V→Prop}
    {s t : V} (p : Path step s t) (diff : q s≠q t) :
    ∃ u v, q u=q s ∧ q v≠q s ∧ step u v := by
  induction p with
  | nil => contradiction
  | @cons x y z h _ ih =>
    by_cases same : q y=q x
    · obtain ⟨u,v,yes,no,ed⟩ := ih (by simpa only [same] using diff)
      exact ⟨u,v,yes.trans same,fun e => no (e.trans same.symm),ed⟩
    · exact ⟨x,y,rfl,same,h⟩

noncomputable section
abbrev Input := DictionaryRun.Input
open DictionaryRun (bandId classBand)

theorem proper (G : Input n m) (e : Fin m) :
    let b := classBand G e
    let q := SparseBands.qmap G.edges b.threshold
    q (G.edges.get e).left≠q (G.edges.get e).right := by
  let B := classBand G e
  have geo := DictionaryRun.geom G e
  change SparseBands.qmap G.edges B.threshold _≠SparseBands.qmap G.edges B.threshold _
  intro same
  apply geo.lower
  apply ((SparseBands.fibers G.edges B.threshold _ _).mp same).mono
  rintro u v ⟨i,w,⟨r,hit,price,ends⟩,low⟩
  by_cases inside : i∈PermanentBands.handles G.edges
  · refine ⟨i,w,⟨r,?_,price,ends⟩,low.trans geo.small⟩
    simpa [PhysicalSpanner.mask,inside] using hit
  · simp [PhysicalSpanner.mask,inside] at hit

theorem witnessed (G : Input n m) (e : Fin m) (side : Bool) :
    let B := classBand G e
    let q := SparseBands.qmap G.edges B.threshold
    let u := if side then (G.edges.get e).right else (G.edges.get e).left
    ∃ j∈PermanentBands.handles G.edges,
      (q (G.edges.get j).left=q u ∨ q (G.edges.get j).right=q u) ∧
      B.threshold≤(G.edges.get j).weight ∧ (G.edges.get j).weight<B.upper := by
  let B := classBand G e
  let q := SparseBands.qmap G.edges B.threshold
  let u := if side then (G.edges.get e).right else (G.edges.get e).left
  let v := if side then (G.edges.get e).left else (G.edges.get e).right
  have routes := (DictionaryRun.geom G e).upperPath
  have other := proper G e
  have route : Path (ThresholdComponents.strictEdge (PhysicalSpanner.mask G.edges (DictionaryRun.core G)) B.upper) u v := by
    cases side with
    | false => exact routes
    | true => exact Kruskal.reverse_path (fun ⟨j,w,inc,price⟩ => ⟨j,w,inc.reverse,price⟩) routes
  have diff : q u≠q v := by cases side; exact other; exact Ne.symm other
  obtain ⟨x,y,first,leaves,j,w,⟨r,found,pr,ends⟩,high⟩ := crosses (q := q) route diff
  by_cases selected : j∈PermanentBands.handles G.edges
  · have eq : G.edges.get j=r := by simpa [PhysicalSpanner.mask,DictionaryRun.core,selected] using found
    subst r
    have separate : q (G.edges.get j).left≠q (G.edges.get j).right := by
      rcases ends with ⟨l,r⟩ | ⟨l,r⟩
      · rw [l,r]; exact fun h => leaves (h.symm.trans first)
      · rw [l,r]; exact fun h => leaves (h.trans first)
    have touch : q (G.edges.get j).left=q u ∨ q (G.edges.get j).right=q u := by
      rcases ends with ⟨l,r⟩ | ⟨l,r⟩
      · exact .inl ((congrArg q l).trans first)
      · exact .inr ((congrArg q r).trans first)
    exact ⟨j,selected,touch,le_of_not_gt (fun low => separate (SparseBands.small_identified G.edges low)),pr ▸ high⟩
  · simp [PhysicalSpanner.mask,DictionaryRun.core,selected] at found

def endpoint (G : Input n m) (e : Fin m) (side : Bool) :
    Fin (DictionaryRun.count G) × Fin n :=
  (bandId G e,SparseBands.qmap G.edges (classBand G e).threshold
    (if side then (G.edges.get e).right else (G.edges.get e).left))

def active (G : Input n m) :=
  ((List.finRange m).flatMap (fun e => [endpoint G e false,endpoint G e true])).dedup

theorem endpoint_mem (G : Input n m) (e : Fin m) (side : Bool) : endpoint G e side∈active G := by
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨e,FiniteMetric.member_range _,by cases side <;> simp⟩

def encode (G : Input n m) (e : Fin m) (side : Bool) : Fin (active G).length :=
  ⟨@List.idxOf _ instBEqOfDecidableEq (endpoint G e side) (active G),by
    apply List.idxOf_lt_length_iff.mpr
    exact endpoint_mem G e side⟩

theorem decode (G : Input n m) (e : Fin m) (side : Bool) :
    (active G).get (encode G e side)=endpoint G e side := by simp [encode]

def anchor (G : Input n m) (c : Fin (DictionaryRun.count G) × Fin n) :=
  ((PermanentBands.selected G.edges).get c.1,c.2)

theorem unique (G : Input n m) : (PermanentBands.selected G.edges).Nodup := by
  let g := PermanentBands.ratio n
  have sep := PermanentBands.separation g (PermanentBands.ratio_large n).le (PermanentBands.weights G.edges) none
  apply List.Pairwise.imp_of_mem _ sep
  intro a b hit _ gap eq
  have first := PermanentBands.starts_sub g (PermanentBands.weights G.edges) none hit
  obtain ⟨i,_,price⟩ := List.mem_map.mp (List.mem_mergeSort.mp first)
  have pos : 0<a := price ▸ G.positive i
  exact (not_lt_of_ge (eq ▸ gap)) (lt_mul_of_one_lt_left pos (PermanentBands.ratio_large n))

theorem anchor_injective (G : Input n m) : Function.Injective (anchor G) := by
  intro u v eq
  obtain ⟨lo,same⟩ := Prod.mk.inj eq
  exact Prod.ext ((List.nodup_iff_injective_get.mp (unique G)) lo) same

def endings (G : Input n m) (i : Fin m) (a : ℝ≥0) : List (ℝ≥0 × Fin n) :=
  let q := SparseBands.qmap G.edges (a/PermanentBands.ratio n)
  [(a,q (G.edges.get i).left),(a,q (G.edges.get i).right)]

def incidences (G : Input n m) :=
  (PermanentBands.handles G.edges).flatMap (fun i =>
    (BandWindows.windows G.edges (G.edges.get i).weight).flatMap (endings G i))

theorem all_endpoints (G : Input n m) (e : Fin m) (side : Bool) :
    anchor G (endpoint G e side) ∈ incidences G := by
  let B := classBand G e
  let a := B.bottom
  let gamma := PermanentBands.ratio n
  obtain ⟨i,tree,ends,low,high⟩ := witnessed G e side
  have ha : a∈PermanentBands.selected G.edges := List.get_mem _ (bandId G e)
  have lower : a≤(G.edges.get i).weight*gamma :=
    (div_le_iff₀ (zero_lt_one.trans (PermanentBands.ratio_large n))).mp low
  have grow : gamma*a≤gamma^2*a := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    rw [pow_two]
    exact le_mul_of_one_le_right zero_le (PermanentBands.ratio_large n).le
  have w : a∈BandWindows.windows G.edges (G.edges.get i).weight :=
    List.mem_filter.mpr ⟨ha,decide_eq_true ⟨by simpa only [mul_comm] using lower,high.le.trans grow⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,tree,List.mem_flatMap.mpr ⟨a,w,?_⟩⟩
  change (a,_)∈[_,_]
  rcases ends with l | r
  · exact List.mem_cons.mpr (.inl (Prod.ext rfl l.symm))
  · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (Prod.ext rfl r.symm))

theorem incidences_bound (G : Input n m) : (incidences G).length≤8*n := by
  have rowSize (i : Fin m) (xs : List ℝ≥0) : (xs.flatMap (endings G i)).length=2*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,endings,Nat.mul_succ]
  have all (is : List (Fin m)) : (is.flatMap (fun i => (BandWindows.windows G.edges (G.edges.get i).weight).flatMap (endings G i))).length≤8*is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons,List.length_append,rowSize,List.length_cons,Nat.mul_succ]
      have bound := BandWindows.four G.edges G.positive (G.edges.get i).weight
      omega
  exact (all _).trans (Nat.mul_le_mul_left _ (tree_size G.edges))

theorem total (G : Input n m) : (active G).length≤8*n := by
  have no : ((active G).map (anchor G)).Nodup :=
    (List.nodup_dedup _).map (anchor_injective G)
  have sub : (active G).map (anchor G) ⊆ incidences G := by
    intro x h
    obtain ⟨p,hin,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,_,hs⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hin)
    rcases List.mem_cons.mp hs with l | r
    · exact l ▸ all_endpoints G e false
    · exact (List.mem_singleton.mp r) ▸ all_endpoints G e true
  simpa only [List.length_map] using ((List.subperm_of_subset no sub).length_le.trans (incidences_bound G))

end
end UndirectedSSSP.BandSites
