import NativeWideForest
import NativeMergeHierarchy
import SSSP.GroupingCosts

/-! Named threshold trees for the wide planner. The comparison sort sees
only retained MSF handles. Their arc-array indices, true prices and distinct
copy endpoints survive in all strict and inclusive subtrees. -/

noncomputable section

namespace UndirectedSSSP.NativeWideMerge

open scoped NNReal
open LocalCopies (Copy Arc Mesh)
open OriginalSSSP (Edges)
open NativeWideBlocks (index position)
open NativeWideForest (Id graph)
open NativeMergeHierarchy (Tree Link)
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)
open Bottleneck (Path)

variable {n m : Nat} (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool)
local notation "ids" => HandledSpanningForest.selected (graph es g mac)

def link (i : Id es g mac) : Link (4*n) (Id es g mac) ℝ≥0 :=
  let e := (graph es g mac).get i
  ⟨e.left,e.right,i,e.weight⟩

private def leHeight {n : Nat} {I : Type*} (x y : Link n I ℝ≥0) := decide (x.height≤y.height)

def order := sort leHeight ((ids).map (link es g mac))
def build := NativeMergeHierarchy.build (order es g mac).1
def cut (admit : ℝ≥0 → Bool) := NativeMergeHierarchy.cutForest (build es g mac) admit

theorem sort_perm : (order es g mac).1.Perm ((ids).map (link es g mac)) := by
  rw [order,sort_correct]
  exact List.mergeSort_perm _ _

theorem ordered : (order es g mac).1.Pairwise (fun x y => x.height≤y.height) := by
  rw [order,sort_correct]
  have trans (x y z : Link (4*n) (Id es g mac) ℝ≥0) (a : leHeight x y=true) (b : leHeight y z=true) :
      leHeight x z=true := decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b))
  have total (x y : Link (4*n) (Id es g mac) ℝ≥0) : (leHeight x y || leHeight y x)=true := by
    simpa only [leHeight,Bool.or_eq_true,decide_eq_true_eq] using le_total x.height y.height
  exact (List.pairwise_mergeSort trans total _).imp of_decide_eq_true

theorem sort_cost : (order es g mac).2 ≤ (ids).length*Accounting.bits (ids).length := by
  let batch := (ids).map (link es g mac)
  have cap : batch.length≤2^Accounting.bits (ids).length := by
    rw [show batch.length=(ids).length from List.length_map _]
    exact Nat.lt_log2_self.le
  simpa only [order,batch,List.length_map] using sort_comparisons leHeight _ batch cap

theorem sort_input : (order es g mac).1.length≤4*n := by
  rw [(sort_perm es g mac).length_eq,List.length_map]
  exact NativeWideForest.event_count es g mac

private theorem actual (admit : ℝ≥0 → Bool) {u v : Fin (4*n)} :
    NativeMergeHierarchy.Arc (order es g mac).1 (fun w => admit w=true) u v ↔
      HandledSpanningForest.Step (graph es g mac) (fun w => admit w=true) u v := by
  constructor
  · rintro ⟨e,found,allow,ends⟩
    obtain ⟨i,retained,rfl⟩ := List.mem_map.mp ((sort_perm es g mac).mem_iff.mp found)
    refine ⟨i,retained,⟨_,rfl,rfl,?_⟩,allow⟩
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩
  · rintro ⟨i,retained,⟨e,found,_,ends⟩,allow⟩
    change some ((graph es g mac).get i)=some e at found
    obtain rfl := Option.some.inj found
    refine ⟨link es g mac i,(sort_perm es g mac).mem_iff.mpr (List.mem_map.mpr ⟨i,retained,rfl⟩),allow,?_⟩
    rcases ends with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨a.symm,b.symm⟩
    · exact .inr ⟨b.symm,a.symm⟩

theorem exact_cut (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    (admit : ℝ≥0 → Bool) (down : ∀ {a b},a≤b → admit b=true → admit a=true) (x y : Copy n) :
    (∃ t∈cut es g mac admit,index x∈t.leaves ∧ index y∈t.leaves) ↔
    position es g mac (fun a => admit (NativeWideBlocks.price es a)) x =
      position es g mac (fun a => admit (NativeWideBlocks.price es a)) y := by
  rw [NativeWideForest.classes es g mac names one admit down]
  apply (NativeMergeHierarchy.cutForest_exact (order es g mac).1 (ordered es g mac) admit down _ _).trans
  exact ⟨Path.mono (fun h => (actual es g mac admit).mp h),Path.mono (fun h => (actual es g mac admit).mpr h)⟩

private theorem fragment {j : Nat} {I W : Type*} (t : Tree j I W) (ok : W → Bool)
    (joined : t.Joined) (unique : t.leaves.Nodup) {u : Tree j I W} (inside : u∈t.cutSubtrees ok) :
    u.Joined ∧ u.leaves.Nodup ∧ ∀ e∈u.links,e∈t.links := by
  induction t with
  | leaf v =>
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨joined,unique,fun _ h => h⟩
  | join l e r il ir =>
    cases yes : ok e.height with
    | true =>
      simp only [Tree.cutSubtrees,yes,ite_true,List.mem_singleton] at inside
      obtain rfl := inside
      exact ⟨joined,unique,fun _ h => h⟩
    | false =>
      simp only [Tree.cutSubtrees,yes,Bool.false_eq_true,ite_false,List.mem_append] at inside
      rcases inside with inL | inR
      · obtain ⟨j,n,p⟩ := il joined.2.2.1 unique.of_append_left inL
        exact ⟨j,n,fun f mem => List.mem_cons_of_mem _ (List.mem_append_left _ (p f mem))⟩
      · obtain ⟨j,n,p⟩ := ir joined.2.2.2 unique.of_append_right inR
        exact ⟨j,n,fun f mem => List.mem_cons_of_mem _ (List.mem_append_right _ (p f mem))⟩

/-- Each emitted subtree carries its genuine MSF IDs. No arbitrary
spanning witness is required when compiling this atom's defining stubs. -/
theorem retained (admit : ℝ≥0 → Bool) {t : Tree (4*n) (Id es g mac) ℝ≥0} (member : t∈cut es g mac admit) :
    t.Joined ∧ t.leaves.Nodup ∧ ∀ e∈t.links,∃ i∈ids,link es g mac i=e := by
  obtain ⟨old,root,subtree⟩ := List.mem_flatMap.mp member
  obtain ⟨r,atRoot⟩ := (NativeMergeHierarchy.mem_forest _ _).mp root
  have good := NativeMergeHierarchy.build_valid (order es g mac).1
  obtain ⟨j,n,l⟩ := fragment old admit (good.joined r old atRoot) (good.unique r old atRoot) subtree
  exact ⟨j,n,fun e mem => List.mem_map.mp ((sort_perm es g mac).mem_iff.mp
    (NativeMergeHierarchy.forest_link (ordered es g mac) root (l e mem)))⟩

end UndirectedSSSP.NativeWideMerge
