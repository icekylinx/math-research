import NativeIntegerRouting

/-! A shared Euler RMQ on integer event ordinals returns an actual
attaining row of a price-sorted forest input. Each endpoint query reads
a constant number of integer cells, even when several prices tie. -/
noncomputable section
namespace UndirectedSSSP.NativeSortedBottleneck
open NativeMergeHierarchy (Link Arc)
open Bottleneck (Path)
open NativeBucketQueries (levels)
variable {n : Nat} {I W : Type*} [LinearOrder W] (xs : List (Link n I W))
def numbered : List (Link n I (Fin xs.length)) :=
  let data := xs.toArray.toVector
  List.ofFn (fun i : Fin xs.length => let e := data.get i; ⟨e.tail,e.head,e.id,i⟩)

def quote : Fin n→Fin n→Option (Fin xs.length) :=
  let cache := NativeIntegerRouting.index (numbered xs)
  fun x y => do
    let k ← NativeForestLCA.query cache x y
    if h : k<xs.length then some ⟨k,h⟩ else none

omit [LinearOrder W] in
theorem lookup (x y : Fin n) (i : Fin xs.length) : quote xs x y=some i ↔
    NativeIntegerRouting.locate (numbered xs) x y=some i.val := by
  change ((NativeIntegerRouting.locate (numbered xs) x y).bind (fun k => if h : k<xs.length then some (⟨k,h⟩:Fin xs.length) else none))=some i ↔ _
  cases found : NativeIntegerRouting.locate (numbered xs) x y with
  | none => simp
  | some k =>
    by_cases h : k<xs.length
    · simp [h,Fin.ext_iff]
    · have ne : k≠i.val := fun eq => h (eq ▸ i.isLt)
      simp [h,ne]

def admits (allow : W→Prop) (i : Nat) := ∃j : Fin xs.length,i=j.val ∧ allow (xs.get j).height

theorem lower (sorted : xs.Pairwise (fun a b => a.height≤b.height)) (allow : W→Prop)
    (down : ∀{a b},a≤b → allow b → allow a) {i j : Nat} (le : i≤j) (ok : admits xs allow j) : admits xs allow i := by
  obtain ⟨t,rfl,cheap⟩ := ok
  let k : Fin xs.length := ⟨i,le.trans_lt t.isLt⟩
  refine ⟨k,rfl,down ?_ cheap⟩
  rcases lt_or_eq_of_le le with less|rfl
  · exact List.pairwise_iff_getElem.mp sorted i t.val k.isLt t.isLt less
  · rfl

omit [LinearOrder W] in
theorem step (allow : W→Prop) (x y : Fin n) :
    NativeIntegerMerge.Step (levels xs.length) (numbered xs) (admits xs allow) x y ↔ Arc xs allow x y := by
  constructor
  · rintro ⟨e,mem,cheap,ways⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨i,here,small⟩ := cheap
    change (levels xs.length).get j=i.val at here
    rw [NativeBucketQueries.levels_read] at here
    obtain rfl := Fin.ext here
    refine ⟨xs.get j,List.get_mem _ _,small,?_⟩
    exact ways.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)
  · rintro ⟨e,mem,cheap,ways⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    refine ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,⟨j,NativeBucketQueries.levels_read j,cheap⟩,?_⟩
    exact ways.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)

theorem exact (sorted : xs.Pairwise (fun a b => a.height≤b.height)) (allow : W→Prop)
    (down : ∀{a b},a≤b → allow b → allow a) (x y : Fin n) (ne : x≠y) :
    Path (Arc xs allow) x y ↔ ∃k,quote xs x y=some k ∧ allow (xs.get k).height := by
  have dam := fun {a b : Nat} (h : a≤b) => lower xs sorted allow down h
  have found := NativeIntegerRouting.spec (numbered xs) (admits xs allow) dam x y ne
  rw [NativeIntegerRouting.state,NativeIntegerMerge.exact _ _ NativeIntegerRouting.ascending _ dam] at found
  constructor
  · intro walk
    obtain ⟨h,read,k,rfl,cheap⟩ := found.mp (walk.mono (fun e => (step xs allow _ _).mpr e))
    exact ⟨k,(lookup xs x y k).mpr read,cheap⟩
  · rintro ⟨k,read,cheap⟩
    exact (found.mpr ⟨k.val,(lookup xs x y k).mp read,k,rfl,cheap⟩).mono (fun e => (step xs allow _ _).mp e)

end UndirectedSSSP.NativeSortedBottleneck
