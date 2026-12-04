import NativeSubatomSparseBranches
import NativeSubatomSparseSeparation

/-! At the external boundary all actual finite events are affordable.
The child names are exactly the complete physical roots. This covers
directed planning rows between different integer LCA trees. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomSparseRoot
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Arc Class)
open NativeSubatomPhysicalForest (Branch Row source)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomMergeEdges (real Point events)
open NativeLocalGatePass (Price)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "bank" => NativeSubatomPhysicalForest.rows es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "stage" => combined K P L none
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "F" => NativeSubatomSparseInput.forest es conn s j
local notation "E" => NativeSubatomSparseInput.rows es conn s j
local notation "at_" => NativeSubatomSparseInput.place es conn s j
local notation "label" => NativeSubatomCutOrder.name es conn s j
def all (w : Price) := decide (w<⊤)
theorem down {a b : Price} (le : a≤b) (ha : all b=true) : all a=true := decide_eq_true (le.trans_lt (of_decide_eq_true ha))
theorem finite : all ⊤=false := decide_eq_false (lt_irrefl _)

theorem roots (x y : Fin (4*n)) : label all x=label all y ↔ ∃t∈base,real x∈t.leaves ∧ real y∈t.leaves := by
  rw [←NativeSubatomMergeCuts.exact es conn s j all down finite]
  constructor
  · intro walk
    have route : Path (Arc bank (fun _ => True)) (real x) (real y) := by
      apply walk.mono
      rintro a b ⟨r,stored,_,ends⟩
      obtain ⟨z,seen⟩ := NativeSubatomEventStream.covers es conn s j r stored
      obtain ⟨i,read⟩ := List.mem_iff_get.mp seen
      change (src).get i=(r,z) at read
      let e : Row es conn s j := ⟨((src).get i).1.tail,((src).get i).1.head,i,i.val⟩
      exact ⟨e,List.mem_ofFn.mpr ⟨i,rfl⟩,trivial,by simpa only [e,read] using ends⟩
    have found := (NativeMergeHierarchy.build_exact bank (NativeSubatomPhysicalForest.ordered es conn s j) (fun _ => True) (fun _ _ => trivial) _ _).mpr route
    obtain ⟨t,seen,same⟩ := (NativeMergeHierarchy.class_in_forest ..).mp found
    have mem : t∈base := by
      change t∈NativeMergeHierarchy.forest (NativeMergeCost.build _).1
      rw [NativeMergeCost.exact];exact seen
    exact ⟨t,mem,Tree.cut_inside _ _ same⟩
  · rintro ⟨t,seen,l,r⟩
    have ordinal (e : Row es conn s j) (mem : e∈t.links) : e.height<B :=
      (NativeSubatomPhysicalForest.known es conn s j seen mem).2.2.symm ▸ e.id.isLt
    have w := NativeForestLinkCuts.connect t (NativeSubatomPhysicalForest.joined es conn s j t seen) B ordinal _ _ l r
    apply w.mono
    rintro a b ⟨e,mem,_,ends⟩
    obtain ⟨left,right,_⟩ := NativeSubatomPhysicalForest.known es conn s j seen mem
    exact ⟨_,NativeSubatomZeroNames.seen es conn s j e.id,decide_eq_true (WithTop.coe_lt_top _),by simpa only [←left,←right] using ends⟩

theorem classes (x y : Fin (4*n)) : Class (NativeIntegerRouting.state E) (·<B) (at_ x) (at_ y) ↔ label all x=label all y := by
  unfold NativeSubatomSparseInput.rows
  rw [NativeSubatomMeetingCuts.replay F (NativeSubatomSparseInput.joined es conn s j) (NativeSubatomSparseInput.ordered es conn s j) (NativeSubatomSparseInput.names es conn s j),roots]
  constructor
  · rintro ⟨v,listed,yes⟩
    rw [NativeSubatomSparseDivergence.forest] at listed
    obtain ⟨u,seen,rfl⟩ := List.mem_map.mp listed
    have ends := Tree.cut_inside _ _ yes
    exact ⟨u,seen,NativeSubatomSparseDivergence.raw es conn s j u seen _ ends.1,NativeSubatomSparseDivergence.raw es conn s j u seen _ ends.2⟩
  · rintro ⟨u,seen,one,two⟩
    have f := NativeSubatomSparseBranches.actual es conn s j u seen
    have cover := NativeSubatomSparseDivergence.covers K P L none u f.joined f.ordered (fun a mem => NativeSubatomSparseBranches.free es conn s j (f.input mem))
    have left := cover _ one
    have right := cover _ two
    refine ⟨stage u,NativeSubatomSparseDivergence.forest es conn s j ▸ List.mem_map.mpr ⟨u,seen,rfl⟩,?_⟩
    change at_ x∈(stage u).leaves at left
    change at_ y∈(stage u).leaves at right
    cases produced : stage u with
    | leaf a => rw [produced] at left right;exact ⟨List.mem_singleton.mp left,List.mem_singleton.mp right⟩
    | join l e r => rw [produced] at left right;exact .inr (.inr ⟨e.height.isLt,left,right⟩)

end UndirectedSSSP.NativeSubatomSparseRoot
