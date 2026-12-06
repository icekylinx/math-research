import NativeGateBuildCost
import NativeShadowQuotient

/-! Integer buckets for every actually emitted shadow link. Strict bucket
cuts are exact original-price cuts at the shared grid boundaries; no
factor-two estimate is used to justify quotient acyclicity. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowBuckets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open ReferenceGateWindows (Windows GlobalPred Location)
open NativeGatePriceIndex (Family)
open NativeGateIndex (table)
open NativeBucketHierarchy (Source)
open NativeGateCatalog (edgeSlots)
open ReferenceShadows (Stamp)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
abbrev Row := Source (H+V) V
  ((HostReferencePairs.representatives (NativeRadialCompiler.referenceGraph q).reference.edges).length+V)

private theorem doubling_positive (fuel : Nat) (a u : ℝ≥0) (positive : 0<a) :
    ∀ v∈NativeGatePriceIndex.doubling fuel a u,0<v := by
  induction fuel generalizing a with
  | zero =>
    intro v mem
    obtain rfl := List.mem_singleton.mp mem
    exact positive
  | succ fuel ih =>
    intro v mem
    unfold NativeGatePriceIndex.doubling at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      exact positive
    · rcases List.mem_cons.mp mem with rfl | later
      · exact positive
      · exact ih (a+a) (add_pos positive positive) v later

theorem table_positive (limit : Nat) (i : Fin (table q limit).values.size) : 0<(table q limit).value i.val := by
  let input := NativeGateCatalog.catalog q limit
  let height := NativeGateHeight.height q
  let sorted := (NativeGatePriceIndex.sortBy Family.low (NativeGatePriceIndex.finiteRows input)).1
  have fit : ∀ w∈sorted,NativeGatePriceIndex.Spread height w.family := by
    intro w mem
    exact NativeGateHeight.catalog_valid q limit w.id w.family
      ((NativeGatePriceIndex.finiteRows_mem input w).mp ((NativeGatePriceIndex.sort_perm Family.low _).mem_iff.mp mem))
  have bands := NativeGatePriceIndex.coalesce_admissible height sorted
    (NativeGatePriceIndex.sort_order Family.low _) fit
  let values := (NativeGatePriceIndex.build height input).values
  have bound : i.val<values.length := by simpa only [values,table,NativeGatePriceIndex.materialize,List.size_toArray] using i.isLt
  have read : (table q limit).value i.val=values[i.val] := by
    rw [Windows.value_at]
    exact List.getElem_toArray _
  rw [read]
  have mem := List.getElem_mem bound
  change values[i.val]∈NativeGatePriceIndex.prices height (NativeGatePriceIndex.coalesce sorted) at mem
  obtain ⟨b,inside,price⟩ := List.mem_flatMap.mp mem
  exact doubling_positive _ _ _ (bands b inside).positive _ price

theorem predecessor_cut {a : Nat} (out : Windows a) {i : Nat} {price : ℝ≥0}
    (pred : GlobalPred out i price) (j : Fin out.values.size) : i<j.val ↔ price<out.value j.val := by
  constructor
  · intro before
    have next : i+1<out.values.size := pred.1
    have order := out.ascending ⟨i+1,next⟩ j (by change i+1≤j.val; omega)
    rw [←out.value_at ⟨i+1,next⟩,←out.value_at j] at order
    exact pred.2.2.1.trans_le order
  · intro cheap
    by_contra! late
    have first : i<out.values.size := (Nat.lt_succ_self _).trans pred.1
    have order := out.ascending j ⟨i,first⟩ late
    rw [←out.value_at j,←out.value_at ⟨i,first⟩] at order
    exact (not_lt_of_ge (order.trans pred.2.1)) cheap

def sources (limit : Nat) : List (Row q) :=
  (NativeShadowForest.gates q limit).map (fun row => (Source.gate row : Row q)) ++
    ((NativeShadowForest.inherited q limit).map (fun row => (Source.inherited row : Row q)) ++
      (NativeShadowForest.corridors q).map (fun row => (Source.corridor row : Row q)))

theorem source_count (limit : Nat) : (sources q limit).length≤66*N := by
  unfold sources
  rw [List.length_append,List.length_map,List.length_append,List.length_map,List.length_map]
  have bound := NativeShadowForest.links_count q limit
  omega

def stamp : Row q → Stamp
  | .gate row => row.demand.stamp
  | .corridor row => toLex (row.price,V+row.dart.1.val)
  | .inherited row => row.stamp

theorem stamp_price (row : Row q) : (ofLex (stamp q row)).1=row.price := by cases row <;> rfl

def location (limit : Nat) (row : Row q) : Option Location := NativeGateIndex.copy q limit (stamp q row)

theorem positive_location (limit : Nat) (row : Row q) (present : row∈sources q limit) (positive : 0<row.price) :
    ∃ loc,location q limit row=some loc ∧ GlobalPred (table q limit) loc.index row.price ∧
      row.price<2*(table q limit).value loc.index := by
  cases row with
  | gate row =>
    have used : row∈NativeShadowForest.gates q limit := by
      simpa [sources] using present
    obtain ⟨loc,found,pred,rounded,_⟩ := NativeGateIndex.gate q limit row used positive
    exact ⟨loc,(NativeGateRangeAssembly.copy_gate (NativeGateIndex.build q limit) 0 row.state row.price).trans found,pred,rounded⟩
  | corridor row =>
    have used : row∈NativeShadowForest.corridors q := by
      simpa [sources] using present
    obtain ⟨loc,found,pred,rounded,_⟩ := NativeGateIndex.cut q limit row used
    exact ⟨loc,(NativeGateRangeAssembly.copy_corridor (NativeGateIndex.build q limit) 0 row.dart.1 row.price).trans found,pred,rounded⟩
  | inherited row =>
    have used : row∈NativeShadowForest.inherited q limit := by
      simpa [sources] using present
    exact NativeGateIndex.inherited q limit row used positive

def key (limit : Nat) (row : Row q) : Nat :=
  if row.price=0 then 0 else ((location q limit row).map (fun loc => loc.index+1)).getD 0

theorem key_cases (limit : Nat) (row : Row q) (present : row∈sources q limit) :
    (row.price=0 ∧ key q limit row=0) ∨
      ∃ loc,location q limit row=some loc ∧ key q limit row=loc.index+1 ∧
        GlobalPred (table q limit) loc.index row.price ∧ row.price<2*(table q limit).value loc.index := by
  by_cases zero : row.price=0
  · exact .inl ⟨zero,by simp [key,zero]⟩
  · obtain ⟨loc,found,pred,rounded⟩ := positive_location q limit row present (lt_of_le_of_ne zero_le (Ne.symm zero))
    exact .inr ⟨loc,found,by simp [key,zero,found],pred,rounded⟩

theorem key_bound (limit : Nat) (row : Row q) (present : row∈sources q limit) :
    key q limit row<(table q limit).values.size+1 := by
  rcases key_cases q limit row present with ⟨_,zero⟩ | ⟨loc,_,eq,pred,_⟩
  · rw [zero]; omega
  · rw [eq]; exact pred.1.trans (Nat.lt_succ_self _)

def bucket (limit : Nat) (row : Row q) (present : row∈sources q limit) : Fin ((table q limit).values.size+1) :=
  ⟨key q limit row,key_bound q limit row present⟩

theorem key_cut (limit : Nat) (row : Row q) (present : row∈sources q limit)
    (j : Fin (table q limit).values.size) : key q limit row<j.val+1 ↔ row.price<(table q limit).value j.val := by
  rcases key_cases q limit row present with ⟨zero,eq⟩ | ⟨loc,_,eq,pred,_⟩
  · rw [eq,zero]
    exact iff_of_true (Nat.zero_lt_succ _) (table_positive q limit j)
  · rw [eq,Nat.add_lt_add_iff_right]
    exact predecessor_cut (table q limit) pred j

def heights (limit : Nat) : Vector ℝ≥0 ((table q limit).values.size+1) :=
  Vector.ofFn (fun i => if i.val=0 then 0 else (table q limit).value (i.val-1))

theorem heights_read (limit : Nat) (i : Fin ((table q limit).values.size+1)) :
    (heights q limit).get i=if i.val=0 then 0 else (table q limit).value (i.val-1) := Vector.getElem_ofFn _

theorem ascending (limit : Nat) (i j : Fin ((table q limit).values.size+1)) (before : i≤j) :
    (heights q limit).get i≤(heights q limit).get j := by
  rw [heights_read,heights_read]
  by_cases iz : i.val=0
  · simp only [iz,ite_true]; exact zero_le
  · have jz : j.val≠0 := by change i.val≤j.val at before; omega
    rw [ite_eq_right iz,ite_eq_right jz]
    have ib : i.val-1<(table q limit).values.size := by have := i.isLt; omega
    have jb : j.val-1<(table q limit).values.size := by have := j.isLt; omega
    rw [Windows.value_at _ ⟨_,ib⟩,Windows.value_at _ ⟨_,jb⟩]
    exact (table q limit).ascending ⟨_,ib⟩ ⟨_,jb⟩ (by change i.val≤j.val at before; change i.val-1≤j.val-1; omega)

theorem bracket (limit : Nat) (row : Row q) (present : row∈sources q limit) :
    (heights q limit).get (bucket q limit row present)≤row.price ∧
      row.price≤2*(heights q limit).get (bucket q limit row present) := by
  rw [heights_read]
  change (if key q limit row=0 then 0 else (table q limit).value (key q limit row-1))≤row.price ∧
    row.price≤2*(if key q limit row=0 then 0 else (table q limit).value (key q limit row-1))
  rcases key_cases q limit row present with ⟨zero,eq⟩ | ⟨loc,_,eq,pred,rounded⟩
  · simp [eq,zero]
  · simpa only [eq,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,Nat.add_sub_cancel_right] using
      And.intro pred.2.1 rounded.le

end UndirectedSSSP.NativeShadowBuckets
