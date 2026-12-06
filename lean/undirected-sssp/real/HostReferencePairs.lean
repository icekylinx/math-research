import ReferenceMST
import BodyRootVolume

/-! Choose one cheapest reference row per unordered hard-site pair. Two
stable integer bucket passes use the actual dense endpoint IDs. The result
keeps the original row ID and never rewrites the physical row table. -/

noncomputable section

namespace UndirectedSSSP.HostReferencePairs

open scoped NNReal
open OriginalOutput (Edge)
open TruncatedPrim (Connected)

variable {n m : Nat}

private def integerPass {E : Type*} (key : E → Fin n) (xs : List E) : List E :=
  let table := BusinessIndex.bucketed (fun e => some (key e)) xs
  (List.finRange n).flatMap table.get

private theorem integer_bucket {E : Type*} (key : E → Fin n) (xs : List E) (i : Fin n) :
    (BusinessIndex.bucketed (fun e => some (key e)) xs).get i = xs.filter (fun e => decide (key e=i)) := by
  simp only [BusinessIndex.bucketed_at,Option.some.injEq]

private theorem integer_pass_perm {E : Type*} (key : E → Fin n) (xs : List E) (distinct : xs.Nodup) :
    (integerPass key xs).Perm xs := by
  let table := BusinessIndex.bucketed (fun e => some (key e)) xs
  have inside (i : Fin n) (x : E) : x∈table.get i ↔ x∈xs ∧ key x=i := by
    simp [table,integer_bucket]
  have nd : ((List.finRange n).flatMap table.get).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro i _
      rw [integer_bucket key xs i]
      exact distinct.filter _
    · apply (List.nodup_finRange n).imp
      intro i j diff x hi hj
      exact diff (((inside i x).mp hi).2.symm.trans ((inside j x).mp hj).2)
  apply (List.perm_ext_iff_of_nodup nd distinct).mpr
  intro x
  constructor
  · intro all
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp all
    exact ((inside i x).mp here).1
  · intro here
    exact List.mem_flatMap.mpr ⟨key x,List.mem_finRange _,(inside (key x) x).mpr ⟨here,rfl⟩⟩

private theorem integer_pass_order {E : Type*} (key : E → Fin n) (xs : List E) (R : E → E → Prop)
    (within : ∀ i, (xs.filter (fun e => decide (key e=i))).Pairwise R)
    (between : ∀ x y, key x<key y → R x y) : (integerPass key xs).Pairwise R := by
  unfold integerPass
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    simpa only [integer_bucket] using within i
  · apply (List.sortedLT_finRange n).pairwise.imp
    intro i j compared x hx y hy
    rw [integer_bucket] at hx hy
    apply between x y
    rw [of_decide_eq_true (List.mem_filter.mp hx).2,of_decide_eq_true (List.mem_filter.mp hy).2]
    exact compared

private def small (edges : OriginalRows.Input n m ℝ≥0) (i : Fin m) : Fin n :=
  min (edges.get i).left (edges.get i).right

private def large (edges : OriginalRows.Input n m ℝ≥0) (i : Fin m) : Fin n :=
  max (edges.get i).left (edges.get i).right

def pairKey (edges : OriginalRows.Input n m ℝ≥0) (i : Fin m) : Fin n ×ₗ Fin n :=
  toLex (small edges i,large edges i)

/-- Stable passes are reversed relative to priority. The second coordinate
is sorted first, then the first coordinate while keeping equal-first order. -/
def ordered (edges : OriginalRows.Input n m ℝ≥0) : List (Fin m) :=
  integerPass (small edges) (integerPass (large edges) (List.finRange m))

theorem ordered_perm (edges : OriginalRows.Input n m ℝ≥0) : (ordered edges).Perm (List.finRange m) := by
  have first := integer_pass_perm (large edges) (List.finRange m) (List.nodup_finRange _)
  have again := first.nodup_iff.mpr (List.nodup_finRange _)
  exact (integer_pass_perm (small edges) _ again).trans first

theorem ordered_pairs (edges : OriginalRows.Input n m ℝ≥0) :
    (ordered edges).Pairwise (fun i j => pairKey edges i ≤ pairKey edges j) := by
  let first := integerPass (large edges) (List.finRange m)
  have lower : first.Pairwise (fun i j => large edges i≤large edges j) := by
    apply integer_pass_order
    · intro j
      apply List.pairwise_of_forall_mem_list
      intro a xa b xb
      rw [of_decide_eq_true (List.mem_filter.mp xa).2,of_decide_eq_true (List.mem_filter.mp xb).2]
    · intro x y h
      exact h.le
  apply integer_pass_order
  · intro j
    apply (lower.filter (fun e => decide (small edges e=j))).imp_of_mem
    intro a b xa xb firstOrder
    apply Prod.Lex.toLex_le_toLex.mpr
    exact .inr ⟨(of_decide_eq_true (List.mem_filter.mp xa).2).trans
      (of_decide_eq_true (List.mem_filter.mp xb).2).symm,firstOrder⟩
  · intro x y h
    exact Prod.Lex.toLex_le_toLex.mpr (.inl h)

theorem same_ends (edges : OriginalRows.Input n m ℝ≥0) (i j : Fin m)
    (same : pairKey edges i=pairKey edges j) :
    ((edges.get i).left=(edges.get j).left ∧ (edges.get i).right=(edges.get j).right) ∨
    ((edges.get i).left=(edges.get j).right ∧ (edges.get i).right=(edges.get j).left) := by
  have pair := congrArg ofLex same
  have lo : small edges i=small edges j := congrArg Prod.fst pair
  have hi : large edges i=large edges j := congrArg Prod.snd pair
  rcases le_total (edges.get i).left (edges.get i).right with hiI | loI <;>
    rcases le_total (edges.get j).left (edges.get j).right with hiJ | loJ
  · exact .inl ⟨by simpa [small,min_eq_left hiI,min_eq_left hiJ] using lo,
      by simpa [large,max_eq_right hiI,max_eq_right hiJ] using hi⟩
  · exact .inr ⟨by simpa [small,min_eq_left hiI,min_eq_right loJ] using lo,
      by simpa [large,max_eq_right hiI,max_eq_left loJ] using hi⟩
  · exact .inr ⟨by simpa [large,max_eq_left loI,max_eq_right hiJ] using hi,
      by simpa [small,min_eq_right loI,min_eq_left hiJ] using lo⟩
  · exact .inl ⟨by simpa [large,max_eq_left loI,max_eq_left loJ] using hi,
      by simpa [small,min_eq_right loI,min_eq_right loJ] using lo⟩

def runs (edges : OriginalRows.Input n m ℝ≥0) : List (BodyRootVolume.Run (Fin m)) :=
  BodyRootVolume.runs (pairKey edges) (ordered edges)

private def comparePrice (edges : OriginalRows.Input n m ℝ≥0) (best next : Fin m) : Fin m :=
  if (edges.get next).weight < (edges.get best).weight then next else best

private theorem minimum_price (edges : OriginalRows.Input n m ℝ≥0) (rest : List (Fin m)) (seed : Fin m) :
    let cheapest := rest.foldl (comparePrice edges) seed
    cheapest∈seed::rest ∧ ∀ i∈seed::rest,(edges.get cheapest).weight≤(edges.get i).weight := by
  induction rest generalizing seed with
  | nil => simp
  | cons row rest ih =>
    let candidate := comparePrice edges seed row
    obtain ⟨retained,minimal⟩ := ih candidate
    have either : candidate=seed ∨ candidate=row := by
      unfold candidate comparePrice
      split <;> simp_all
    have lowLeft : (edges.get candidate).weight≤(edges.get seed).weight := by
      unfold candidate comparePrice
      split
      · rename_i better; exact better.le
      · rfl
    have lowRight : (edges.get candidate).weight≤(edges.get row).weight := by
      unfold candidate comparePrice
      split
      · rfl
      · rename_i worse; exact le_of_not_gt worse
    change (rest.foldl (comparePrice edges) candidate) ∈ seed::row::rest ∧ _
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp retained with eq | tail
      · rcases either with same | same
        · exact List.mem_cons.mpr (.inl (eq.trans same))
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (eq.trans same))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    · intro i hi
      have low := minimal candidate List.mem_cons_self
      rcases List.mem_cons.mp hi with rfl | other
      · exact low.trans lowLeft
      · rcases List.mem_cons.mp other with rfl | tail
        · exact low.trans lowRight
        · exact minimal i (List.mem_cons_of_mem _ tail)

def representative (edges : OriginalRows.Input n m ℝ≥0) (group : BodyRootVolume.Run (Fin m)) : Fin m :=
  group.rest.foldl (comparePrice edges) group.first

theorem representative_minimum (edges : OriginalRows.Input n m ℝ≥0) (group : BodyRootVolume.Run (Fin m)) :
    representative edges group ∈ group.members ∧
      ∀ i ∈ group.members, (edges.get (representative edges group)).weight≤(edges.get i).weight :=
  minimum_price edges group.rest group.first

/-- The selected values are original reference row IDs. Grouping leaves
the original edge vector unchanged. -/
def representatives (edges : OriginalRows.Input n m ℝ≥0) : List (Fin m) :=
  (runs edges).map (representative edges)

private theorem representative_key (edges : OriginalRows.Input n m ℝ≥0) (group : BodyRootVolume.Run (Fin m))
    (belongs : group ∈ runs edges) : pairKey edges (representative edges group)=pairKey edges group.first :=
  BodyRootVolume.run_homogeneous (pairKey edges) _ belongs _ (representative_minimum edges group).1

theorem distinct_pairs (edges : OriginalRows.Input n m ℝ≥0) :
    ((representatives edges).map (pairKey edges)).Nodup := by
  have separated := BodyRootVolume.run_separation (pairKey edges) (ordered edges) (ordered_pairs edges)
  simp only [representatives,List.map_map]
  apply List.pairwise_map.mpr
  apply separated.imp_of_mem
  intro a b here there lt
  simp only [Function.comp_def,representative_key edges a here,representative_key edges b there]
  exact ne_of_lt lt

theorem every_row_represented (edges : OriginalRows.Input n m ℝ≥0) (row : Fin m) :
    ∃ best ∈ representatives edges, pairKey edges best=pairKey edges row ∧
      (edges.get best).weight≤(edges.get row).weight := by
  have sorted : row ∈ ordered edges := (ordered_perm edges).mem_iff.mpr (List.mem_finRange row)
  have array : (runs edges).flatMap BodyRootVolume.Run.members = ordered edges :=
    BodyRootVolume.runs_flatten _ _
  rw [←array] at sorted
  obtain ⟨group,found,contains⟩ := List.mem_flatMap.mp sorted
  have same := BodyRootVolume.run_homogeneous (pairKey edges) _ found _ contains
  exact ⟨representative edges group,List.mem_map.mpr ⟨group,found,rfl⟩,
    (representative_key edges group found).trans same.symm,(representative_minimum edges group).2 _ contains⟩

theorem comparisons (edges : OriginalRows.Input n m ℝ≥0) :
    ((runs edges).map (fun g => g.rest.length)).sum+(runs edges).length=m := by
  have data : ((runs edges).flatMap BodyRootVolume.Run.members).length=m := by
    unfold runs
    rw [BodyRootVolume.runs_flatten,(ordered_perm edges).length_eq,List.length_finRange]
  rw [List.length_flatMap] at data
  have count (groups : List (BodyRootVolume.Run (Fin m))) :
      (groups.map (fun g => g.rest.length)).sum+groups.length = (groups.map (fun g => g.members.length)).sum := by
    induction groups with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,BodyRootVolume.Run.members] at ih ⊢
      omega
  exact (count (runs edges)).trans data

def representativeIds (edges : OriginalRows.Input n m ℝ≥0) : Vector (Fin m) (representatives edges).length :=
  ⟨(representatives edges).toArray,by simp⟩

def reduce (edges : OriginalRows.Input n m ℝ≥0) : OriginalRows.Input n (representatives edges).length ℝ≥0 :=
  (representativeIds edges).map edges.get

theorem reduced_row (edges : OriginalRows.Input n m ℝ≥0) (i : Fin (representatives edges).length) :
    (reduce edges).get i = edges.get ((representativeIds edges).get i) :=
  Vector.getElem_map _ i.isLt

theorem reduced_covers (edges : OriginalRows.Input n m ℝ≥0) (row : Fin m) :
    ∃ j : Fin (representatives edges).length,
      pairKey edges ((representativeIds edges).get j)=pairKey edges row ∧
        ((reduce edges).get j).weight≤(edges.get row).weight := by
  obtain ⟨best,member,same,low⟩ := every_row_represented edges row
  obtain ⟨ordinal,within,read⟩ := List.mem_iff_getElem.mp member
  let j : Fin (representatives edges).length := ⟨ordinal,within⟩
  have value : (representativeIds edges).get j=best := by simpa [representativeIds,Vector.get,j] using read
  refine ⟨j,?_⟩
  rw [reduced_row,value]
  exact ⟨same,low⟩

private def tagged (edges : OriginalRows.Input n m ℝ≥0) :=
  TruncatedPrim.tagged (NativeGrid.record edges)

theorem reduced_ends (edges : OriginalRows.Input n m ℝ≥0) (row : Fin m) :
    ∃ j : Fin (representatives edges).length,
      (((reduce edges).get j).left=(edges.get row).left ∧ ((reduce edges).get j).right=(edges.get row).right ∨
       ((reduce edges).get j).left=(edges.get row).right ∧ ((reduce edges).get j).right=(edges.get row).left) ∧
      ((reduce edges).get j).weight≤(edges.get row).weight := by
  obtain ⟨j,yes,w⟩ := reduced_covers edges row
  have ends := same_ends edges ((representativeIds edges).get j) row yes
  exact ⟨j,reduced_row edges j ▸ ends,w⟩

theorem reduced_connected (edges : OriginalRows.Input n m ℝ≥0) (full : Connected (tagged edges)) :
    Connected (tagged (reduce edges)) := by
  intro S member proper
  obtain ⟨⟨i,orient⟩,cross⟩ := full S member proper
  obtain ⟨j,ends,_⟩ := reduced_ends edges i
  rcases ends with ⟨left,right⟩ | ⟨left,right⟩
  · refine ⟨(j,orient),?_⟩
    cases orient <;> simpa [tagged,TruncatedPrim.eligible,TruncatedPrim.tail,TruncatedPrim.head,
      TruncatedPrim.tagged,NativeGrid.record,left,right] using cross
  · refine ⟨(j,!orient),?_⟩
    cases orient <;> simpa [tagged,TruncatedPrim.eligible,TruncatedPrim.tail,TruncatedPrim.head,
      TruncatedPrim.tagged,NativeGrid.record,left,right] using cross

/-- The MST of the reduced graph uses the real selected representatives.
Every original row has a replacement with no larger numerical edge price. -/
theorem original_row_replacement (edges : OriginalRows.Input n m ℝ≥0) (full : Connected (tagged edges)) (row : Fin m) :
    let graph := tagged (reduce edges)
    let tree := HandledPrimMST.four graph (reduced_connected edges full)
    MSTCutReplacement.Reach graph
      (tree.kept.toFinset.filter (fun j => ((reduce edges).get j).weight≤(edges.get row).weight))
      (edges.get row).left (edges.get row).right := by
  let graph := tagged (reduce edges)
  let conn := reduced_connected edges full
  let tree := HandledPrimMST.four graph conn
  obtain ⟨i,ordered,low⟩ := reduced_ends edges row
  have path : MSTCutReplacement.Reach graph tree.kept.toFinset (graph.edge i).x (graph.edge i).y :=
    (HandledPrimMST.spanning graph conn _ _).mono (fun ⟨d,keep,src,dst⟩ => ⟨d,List.mem_toFinset.mpr keep,src,dst⟩)
  have below := MSTCutReplacement.replacement graph tree.kept.toFinset i
    (fun j good => tree.witnessed j (List.mem_toFinset.mp good)) path
  let kept := tree.kept.toFinset.filter (fun j => ((reduce edges).get j).weight≤(edges.get row).weight)
  have transfer : MSTCutReplacement.Reach graph kept ((reduce edges).get i).left ((reduce edges).get i).right := by
    apply below.mono
    rintro x y ⟨d,member,beginAt,endAt⟩
    obtain ⟨chosen,price⟩ := Finset.mem_filter.mp member
    have numerical : ((reduce edges).get d.1).weight≤((reduce edges).get i).weight := by
      change toLex (((reduce edges).get d.1).weight,d.1) ≤ toLex (((reduce edges).get i).weight,i) at price
      rcases Prod.Lex.toLex_le_toLex.mp price with lt | ⟨same,_⟩
      · exact lt.le
      · exact same.le
    exact ⟨d,Finset.mem_filter.mpr ⟨chosen,numerical.trans low⟩,beginAt,endAt⟩
  rcases ordered with ⟨left,right⟩ | ⟨left,right⟩
  · exact left ▸ right ▸ transfer
  · have backward := Kruskal.reverse_path (r := MSTCutReplacement.Arc graph kept) ?_ transfer
    · exact left ▸ right ▸ backward
    · rintro x y ⟨⟨i,b⟩,member,rfl,rfl⟩
      refine ⟨(i,!b),member,?_,?_⟩ <;> cases b <;> rfl

section Geometry
variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m} {p : OriginalMarks.Prepared es s k}

theorem reference_connected (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) :
    Connected (tagged (reduce (HostReference.compile g factor included).edges)) :=
  reduced_connected _ (ReferenceMST.connected g factor positive included originalConnected)

/-- Run the rooted handled MST on the actual cheapest-pair representatives.
Its edge IDs translate to original reference IDs through `representativeIds`. -/
def rooted (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (positive : ∀ i, 0<(es i).cost)
    (included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true)
    (originalConnected : Connected (TruncatedPrim.tagged es)) (source : HostReference.Vertex (HostReference.layout g)) :=
  HandledPrimMST.rooted (tagged (reduce (HostReference.compile g factor included).edges))
    (reference_connected g factor positive included originalConnected) source

end Geometry
end UndirectedSSSP.HostReferencePairs
