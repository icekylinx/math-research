import ReferenceOwnerDepth
import ReferenceSparseCosts
import ScaleStarts
import GraphMarks
import BusinessIndex

/-! Charge each genuinely small positive owner radius to its own coarse
pivot. At every charged site the physical owner walk remains below the
old bottleneck plateau, so the entire bucket sits in one actual old
strict component. -/

noncomputable section

namespace UndirectedSSSP.ReferenceWideRoots

open scoped NNReal BigOperators
open Bottleneck (Path Below)
open ReferenceDetours (Host Pivot)
open ReferenceOwners (PaidRoute)
open OriginalOutput (OriginalWalk)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Result" => ReferencePivots.Result g included

private abbrev oldModel (g : HardeningPipeline.Geometry es p) := g.stage.old.data
private abbrev numbered (g : HardeningPipeline.Geometry es p) := MarkedMST.reindex es (oldModel g).address

private theorem old_hasMark (g : HardeningPipeline.Geometry es p) :
    ∃ q : MarkTree.Site (oldModel g).tree, MarkTree.mark q := by
  exact ⟨(NearGraph.number (oldModel g).tree).symm ((oldModel g).address s),
    ((oldModel g).marks s).mpr p.pick.source⟩

def oldBottleneck (g : HardeningPipeline.Geometry es p) (x : Fin n) : ℝ≥0 :=
  NearGraph.level (oldModel g).tree ((oldModel g).address x)

private theorem numbered_back (g : HardeningPipeline.Geometry es p) {x y : NearGraph.V (oldModel g).tree}
    {w : ℝ≥0} (arc : Kruskal.edges (numbered g) x w y) :
    OriginalMarks.Arc es ((oldModel g).address.symm x) w ((oldModel g).address.symm y) := by
  obtain ⟨row,found,price,ends⟩ := arc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp found
  refine ⟨i,price.symm,?_⟩
  rcases ends with ⟨first,last⟩ | ⟨first,last⟩
  · exact .inl ⟨(oldModel g).address.injective (by simpa using first.symm),
      (oldModel g).address.injective (by simpa using last.symm)⟩
  · exact .inr ⟨(oldModel g).address.injective (by simpa using first.symm),
      (oldModel g).address.injective (by simpa using last.symm)⟩

private theorem numbered_forward (g : HardeningPipeline.Geometry es p)
    {x y : Fin n} {w : ℝ≥0} (arc : OriginalMarks.Arc es x w y) :
    Kruskal.edges (numbered g) ((oldModel g).address x) w ((oldModel g).address y) := by
  obtain ⟨i,price,ends⟩ := arc
  let row : Kruskal.Edge (NearGraph.V (oldModel g).tree) ℝ≥0 :=
    ⟨(oldModel g).address (es i).x,(es i).cost,(oldModel g).address (es i).y⟩
  refine ⟨row,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,price.symm,?_⟩
  rcases ends with ⟨first,last⟩ | ⟨first,last⟩
  · exact .inl ⟨congrArg (oldModel g).address first.symm,congrArg (oldModel g).address last.symm⟩
  · exact .inr ⟨congrArg (oldModel g).address first.symm,congrArg (oldModel g).address last.symm⟩

private theorem reverse_route {a b : Fin n} {l : Nat} {w : ℝ≥0}
    (route : TreeUpper.Route (OriginalMarks.Arc es) a b l w) :
    Hardening.Walk (OriginalMarks.Arc es) b a w := by
  induction route with
  | nil => exact .nil
  | cons arc before ih => simpa only [add_comm] using Hardening.Walk.snoc ih (OriginalMarks.reverse arc)

/-- The exact original nearest-old price is bounded by the old tree
enclosure, hence by the actual old bottleneck times the marking threshold. -/
theorem old_enclosure (g : HardeningPipeline.Geometry es p) (x : Fin n) :
    g.stage.old.label x≤(k:ℝ≥0)*oldBottleneck g x := by
  let v := (oldModel g).address x
  have caps := NearGraph.levels (old_hasMark g) g.stage.old.branches v
  obtain ⟨mark,selected,n,treePath⟩ := NearGraph.upper_attained (oldModel g).mst (old_hasMark g) v
  have actual : OriginalMarks.selected p ((oldModel g).address.symm mark)=true :=
    ((oldModel g).marks ((oldModel g).address.symm mark)).mp (by simpa using selected)
  have lifted := treePath.lift (oldModel g).address.symm (numbered_back g)
  have route : Hardening.Walk (OriginalMarks.Arc es) x ((oldModel g).address.symm mark)
      (NearGraph.upper (oldModel g).tree v) := by
    simpa [v] using reverse_route lifted
  exact ((g.stage.old.exact x).2 _ _ actual route).trans caps.2

private theorem replace_original_walk {x y : Fin n} {w : ℝ≥0}
    (route : OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) x y w) :
    Path (Below (OriginalMarks.Arc es) w) x y := by
  induction route with
  | nil => exact .nil _
  | @snoc a b len cost id before step _ ih =>
    obtain ⟨row,read,price,ends⟩ := step
    have rowEq : (HardeningPipeline.edges es).get id=row := Option.some.inj read
    rw [HardeningPipeline.edges_get] at rowEq
    subst row
    have arc : OriginalMarks.Arc es a cost b := by
      refine ⟨id,price,?_⟩
      rcases ends with ⟨left,right⟩ | ⟨left,right⟩
      · exact .inl ⟨left,right⟩
      · exact .inr ⟨right,left⟩
    exact (ih.mono (fun ⟨v,edge,h⟩ => ⟨v,edge,h.trans (le_add_right le_rfl)⟩)).append
      (.cons ⟨cost,arc,le_add_left le_rfl⟩ (.nil _))

private theorem physical_bottleneck (out : Result) {root x vs ids radius}
    (route : PaidRoute out root x vs ids radius) :
    Path (Below (OriginalMarks.Arc es) radius)
      (HostReference.site out.reference.index root) (HostReference.site out.reference.index x) := by
  induction route with
  | seed => exact .nil _
  | @step a b vs ids r i before edge fresh ih =>
    let graph := ReferenceMarkedForest.graph (HostReferencePairs.reduce out.reference.edges)
    obtain ⟨step,kept,_⟩ := (ReferenceMarkedForest.selected_row _ _ _ _ _ _).mp edge
    obtain ⟨e,read,_,ends⟩ := step
    have same : (HostReferencePairs.reduce out.reference.edges).get i=e := Option.some.inj read
    have actual : ∃ dart : TruncatedPrim.Dart (HostReferencePairs.representatives out.reference.edges).length,
        dart.1=i ∧ TruncatedPrim.tail graph dart=a ∧ TruncatedPrim.head graph dart=b := by
      rcases ends with ⟨left,right⟩ | ⟨right,left⟩
      · exact ⟨(i,false),rfl,(congrArg OriginalOutput.Edge.left same).trans left,
          (congrArg OriginalOutput.Edge.right same).trans right⟩
      · exact ⟨(i,true),rfl,(congrArg OriginalOutput.Edge.right same).trans left,
          (congrArg OriginalOutput.Edge.left same).trans right⟩
    obtain ⟨dart,key,source,dest⟩ := actual
    have lift := ReferenceCorridors.dart_walk out dart
    rw [source,dest] at lift
    have latest := replace_original_walk lift
    have paid : ReferenceCorridors.price out dart≤max r ((HostReferencePairs.reduce out.reference.edges).get i).weight := by
      change ((HostReferencePairs.reduce out.reference.edges).get dart.1).weight≤_
      rw [key]
      exact le_max_right _ _
    exact (ih.mono (fun ⟨w,e,h⟩ => ⟨w,e,h.trans (le_max_left _ _)⟩)).append
      (latest.mono (fun ⟨w,e,h⟩ => ⟨w,e,h.trans paid⟩))

private theorem light_walk (g : HardeningPipeline.Geometry es p)
    {x y : Fin n} {price : ℝ≥0} (path : Path (Below (OriginalMarks.Arc es) price) x y)
    (small : price<oldBottleneck g x) :
    NearGraph.atom (numbered g) ((oldModel g).address x)=NearGraph.atom (numbered g) ((oldModel g).address y) ∧
      oldBottleneck g x=oldBottleneck g y := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons a b c step tail ih =>
    obtain ⟨w,arc,cost⟩ := step
    have literal := numbered_forward g arc
    have below : w<NearGraph.level (oldModel g).tree ((oldModel g).address a) := cost.trans_lt small
    have light := NearGraph.light_spec.mpr ⟨literal, below.trans_le (le_max_left _ _)⟩
    have levels := NearGraph.plateau_step (oldModel g).mst (old_hasMark g) light
    obtain ⟨move,prices⟩ := ih (small.trans_eq levels.1)
    exact ⟨(NearGraph.components_join light).trans move,levels.1.trans prices⟩

structure Purchase (out : Result) where
  host : Host out
  owner : Pivot out
  price : ℝ≥0

/-- Only the actual stored positive arm radius and the cached exact old
price take part in this test. The old-component witnesses below are used
solely for charging, and add no work to this pass. -/
def candidate (out : Result) (bank : ReferenceOwners.Bank out) (h : Host out) : Option (Purchase out) :=
  (bank.get h).bind fun item =>
    if 0<item.radius ∧ (2*k:Nat)*item.radius<g.stage.old.label (HostReference.site out.reference.index h) then
      some ⟨h,item.arm.owner,item.radius⟩
    else none

def purchases (out : Result) : List (Purchase out) :=
  let bank := ReferenceOwners.recover out
  (List.finRange out.reference.index.size).filterMap (candidate out bank)

def buckets (out : Result) : Vector (List (Purchase out)) out.selection.pivots.length :=
  BusinessIndex.bucketed (fun buy => some buy.owner) (purchases out)

private theorem purchase_native (out : Result) {row : Purchase out} (found : row∈purchases out) :
    ∃ item, (ReferenceOwners.recover out).get row.host=some item ∧ row.owner=item.arm.owner ∧ row.price=item.radius ∧
      0<row.price ∧ (2*k:Nat)*row.price<g.stage.old.label (HostReference.site out.reference.index row.host) := by
  obtain ⟨h,_,read⟩ := List.mem_filterMap.mp found
  unfold candidate at read
  cases atH : (ReferenceOwners.recover out).get h with
  | none => simp [atH] at read
  | some item =>
    simp only [atH,Option.bind_some] at read
    split at read <;> rename_i wanted
    · have eq := Option.some.inj read
      cases eq
      exact ⟨item,atH,rfl,rfl,wanted⟩
    · contradiction

theorem purchase_same_atom (out : Result) {row : Purchase out} (found : row∈purchases out) :
    let x := HostReference.site out.reference.index row.host
    let h := (ReferenceDetours.pivotSites out).get row.owner
    NearGraph.atom (numbered g) ((oldModel g).address x)=NearGraph.atom (numbered g) ((oldModel g).address h) ∧
      0<oldBottleneck g h := by
  obtain ⟨item,read,owns,price,pos,short⟩ := purchase_native out found
  obtain ⟨vs,ids,route⟩ := ReferenceOwners.recovered_paid_route out read
  let x := HostReference.site out.reference.index row.host
  let h := (ReferenceDetours.pivotSites out).get row.owner
  have limit : row.price<oldBottleneck g x := by
    by_contra! big
    have mul := mul_le_mul_of_nonneg_left big (zero_le : 0≤(k:ℝ≥0))
    have factor : (k:ℝ≥0)*row.price≤(2*k:Nat)*row.price := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast show k≤2*k by omega
    exact (not_lt_of_ge (old_enclosure g x |>.trans (mul.trans factor))) short
  have reverse : Path (Below (OriginalMarks.Arc es) row.price) x h := by
    have physical := physical_bottleneck out route
    rw [ReferenceDetours.pivot_host_site,←owns,←price] at physical
    exact Kruskal.reverse_path (fun ⟨w,e,low⟩ => ⟨w,OriginalMarks.reverse e,low⟩) physical
  obtain ⟨rooted,levels⟩ := light_walk g reverse limit
  exact ⟨rooted,(pos.trans limit).trans_eq levels⟩

private theorem candidate_id (out : Result) (bank : ReferenceOwners.Bank out) (h : Host out)
    {row : Purchase out} (read : candidate out bank h=some row) : row.host=h := by
  unfold candidate at read
  cases atH : bank.get h with
  | none => simp [atH] at read
  | some item =>
    simp only [atH,Option.bind_some] at read
    split at read
    · exact (congrArg Purchase.host (Option.some.inj read)).symm
    · contradiction

private theorem purchases_distinct (out : Result) : ((purchases out).map Purchase.host).Nodup := by
  let bank := ReferenceOwners.recover out
  have reads : (fun h => (candidate out bank h).map Purchase.host) =
      Option.guard (fun h => (candidate out bank h).isSome) := by
    funext h
    cases found : candidate out bank h with
    | none => simp [found,Option.guard]
    | some row => simp [Option.guard,found,candidate_id out bank h found]
  rw [purchases,List.map_filterMap,reads,List.filterMap_eq_filter]
  exact (List.nodup_finRange _).filter _

theorem bucket_at (out : Result) (pivot : Pivot out) :
    (buckets out).get pivot=(purchases out).filter (fun row => decide (row.owner=pivot)) := by
  unfold buckets
  rw [BusinessIndex.bucketed_at]
  simp only [Option.some.injEq]

/-- All charged sites of a particular actual coarse pivot lie in the
same old strict atom, so there are at most k such purchases. -/
theorem bucket_cap (out : Result) (pivot : Pivot out) :
    ((buckets out).get pivot).length≤k := by
  rw [bucket_at]
  let own := (purchases out).filter (fun row => decide (row.owner=pivot))
  let site := HostReference.site out.reference.index
  let h := (ReferenceDetours.pivotSites out).get pivot
  let places := own.map (fun row => (oldModel g).address (site row.host))
  have nodup : places.Nodup := by
    have contained : List.Sublist (own.map Purchase.host) ((purchases out).map Purchase.host) :=
      List.Sublist.map _ List.filter_sublist
    have actual := contained.nodup (purchases_distinct out)
    have output : places=(own.map Purchase.host).map (fun j => (oldModel g).address (site j)) := by
      simp [places,List.map_map,Function.comp_def]
    rw [output]
    exact actual.map (fun _ _ eq => out.reference.index.unique ((oldModel g).address.injective eq))
  by_cases empty : own=[]
  · change own.length≤k
    rw [empty]
    exact Nat.zero_le _
  · have nonempty : ∃ row,row∈own := List.exists_mem_of_ne_nil own empty
    obtain ⟨first,member⟩ := nonempty
    obtain ⟨present,approved⟩ := List.mem_filter.mp member
    have seen := (purchase_same_atom out present).2
    rw [decide_eq_true_eq.mp approved] at seen
    have subset : places.toFinset⊆NearGraph.members (numbered g) ((oldModel g).address h) := by
      intro z seen
      obtain ⟨row,found,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp seen)
      obtain ⟨registered,belongs⟩ := List.mem_filter.mp found
      have agree := (purchase_same_atom out registered).1
      rw [decide_eq_true_eq.mp belongs] at agree
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,agree.symm⟩
    have count := Finset.card_le_card subset
    rw [List.toFinset_card_of_nodup nodup] at count
    have bound := NearGraph.atom_card (oldModel g).mst (old_hasMark g) g.stage.old.branches ((oldModel g).address h) seen
    simpa [places,own] using count.trans bound

private theorem count_buckets (out : Result) (rows : List (Purchase out)) :
    (∑ j : Pivot out,(rows.filter (fun row => decide (row.owner=j))).length)=rows.length := by
  induction rows with
  | nil => simp
  | cons first tail ih =>
    have one : (∑ j : Pivot out, if first.owner=j then 1 else 0)=1 := by
      rw [Finset.sum_eq_single first.owner]
      · simp
      · intro j _ different
        simp [Ne.symm different]
      · simp
    have extend (j : Pivot out) :
        ((first::tail).filter (fun row => decide (row.owner=j))).length =
          (tail.filter (fun row => decide (row.owner=j))).length + if first.owner=j then 1 else 0 := by
      by_cases same : first.owner=j <;> simp [same]
    simp_rw [extend]
    rw [Finset.sum_add_distrib,ih,one]
    rfl

theorem purchases_count (out : Result) : (purchases out).length≤out.selection.pivots.length*k := by
  rw [←count_buckets]
  calc
    _ = ∑ j : Pivot out, ((buckets out).get j).length := by
      apply Finset.sum_congr rfl
      intro pivot _
      rw [bucket_at]
    _ ≤ ∑ _ : Pivot out, k := Finset.sum_le_sum (fun j _ => bucket_cap out j)
    _ = _ := by simp [Pivot,Nat.mul_comm]

/-- Multiply the number of actual exception starts by one block.
Both the floor and the sparse-pivot term absorb without a
per-site logarithm. -/
theorem exception_charge (out : Result) (square : k^2≤ReferencePivots.cap n)
    (unit : Nat) (small : k^2≤unit*(n+2)) :
    (purchases out).length*k≤17*(unit+1)*(n+2) := by
  let p := out.selection.pivots.length
  let cap := ReferencePivots.cap n
  have floor : (n/cap)*k^2≤n :=
    (Nat.mul_le_mul_left _ square).trans (Nat.div_mul_le_self _ _)
  have count := Nat.mul_le_mul_right k (purchases_count out)
  have pivots := Nat.mul_le_mul_right (k^2) out.pivot_bound
  change out.selection.pivots.length*k^2≤17*(1+n/cap)*k^2 at pivots
  calc
    _ ≤ p*(k^2) := count.trans_eq (by rw [pow_two,Nat.mul_assoc])
    _ ≤ 17*(1+n/cap)*k^2 := pivots
    _ = 17*(k^2+(n/cap)*k^2) := by ring
    _ ≤ 17*(unit*(n+2)+n) := Nat.mul_le_mul_left 17 (Nat.add_le_add small floor)
    _ ≤ 17*((unit+1)*(n+2)) := Nat.mul_le_mul_left 17 (by rw [Nat.add_mul,Nat.one_mul]; omega)
    _ = _ := by rw [Nat.mul_assoc]

private theorem block_bit_lengths (n : Nat) :
    (Accounting.blockSize n)^2≤ReferencePivots.cap n ∧
      (Accounting.blockSize n)^2≤32*(n+2) := by
  let bits := Accounting.bits (n+2)
  have two : 2≤bits := LocalCosts.bits_mono (show 2≤n+2 by omega)
  have t : Accounting.T n≤bits := by
    have first := Accounting.bits_le (Accounting.iter_pos 2 n)
    have last := Accounting.bits_le (Accounting.iter_pos 1 n)
    exact first.trans last
  have block : Accounting.blockSize n≤2*bits :=
    (Accounting.block_bounds n).2.trans (Nat.mul_le_mul_left 2 t)
  have s : (Accounting.blockSize n)^2≤4*bits^2 :=
    (Nat.pow_le_pow_left block _).trans_eq (by rw [Nat.mul_pow])
  have four : 4≤bits^2 := by
    change 2^2≤bits^2
    exact Nat.pow_le_pow_left two 2
  have cap : 4*bits^2≤ReferencePivots.cap n := by
    calc
      _ ≤ bits^2*bits^2 := Nat.mul_le_mul_right _ four
      _ = bits^4 := by rw [←Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : 4*bits^2≤32*(n+2) :=
    (Nat.mul_le_mul_left 4 (ScaleAccounting.power_bits (n+2) 2 (by decide) (by omega))).trans_eq (by ring)
  exact ⟨s.trans cap,s.trans linear⟩

theorem paper_exception_charge (out : Result) (block : k=Accounting.blockSize n) :
    (purchases out).length*k≤561*(n+2) := by
  have h := block_bit_lengths n
  rw [←block] at h
  exact exception_charge out h.1 32 h.2

/-- One block of startup work per actual inherited scale, fine mark and
strict-component exception is linear. The inherited scales are computed
by the literal native hardening purchase and large-component tables. -/
theorem startup_charge (out : Result) (positive : ∀ i,0<(es i).cost)
    (eta : ℝ≥0) (d : Nat) (hd : 0<d) (G A : ℝ≥0) (M H₀ : ℝ)
    (half : 2*d=k) (block : k=Accounting.blockSize n) :
    let old := ScaleStarts.nativeStarts (HardeningPipeline.edges es) g.stage.old.label d G A
    let fine := ReferenceSparseCosts.fineMarks out eta positive k (by omega)
    (old+fine.card+(purchases out).length)*k≤568*(n+2) := by
  intro old fine
  have hk : 0<k := by omega
  have olds := ScaleStarts.native_starts_le (HardeningPipeline.edges es) g.stage.old.label d hd G A M H₀
  change old≤_ at olds
  rw [half,block] at olds
  have before := Accounting.root_charge n old olds
  rw [←block] at before
  have newFine := ReferenceSparseCosts.fine_marks_original out eta positive k hk
  change fine.card≤_ at newFine
  have steps := Nat.mul_le_mul_right k newFine
  rw [Nat.add_mul,Nat.one_mul] at steps
  have cut := Nat.div_mul_le_self (n+1) k
  have kBound : k≤2*(n+2) := by
    rw [block]
    exact (Accounting.block_bounds n).2.trans (Nat.mul_le_mul_left 2 (Accounting.iter_le 3 n))
  have after := paper_exception_charge out block
  rw [Nat.add_mul,Nat.add_mul]
  omega

end UndirectedSSSP.ReferenceWideRoots
