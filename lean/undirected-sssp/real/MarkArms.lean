import GraphMarks

/-! Existence of actual simple tree arms with nonincreasing computed minimax
levels. The program uses the independent exact additive reroot as its upper
price; this proof arm is used solely for the bound on calendar volume. -/
namespace UndirectedSSSP.MarkArms
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W Route)
open UndirectedSSSP.NearGraph
open UndirectedSSSP.Bottleneck (Path Below)
open UndirectedSSSP.NearestMarks (Walk tails)
open Relation (ReflTransGen)
noncomputable section

/-- A directed actual input-tree edge admissible for a descending witness. -/
def Good (g : MarkTree.Tree W) (u v : V g) : Prop :=
  ∃ w, treeEdge g u w v ∧ w ≤ level g u ∧ level g v ≤ level g u

private def lowerSites (g : MarkTree.Tree W) (v : V g) :=
  Finset.univ.filter (fun u : V g => level g u < level g v)

private theorem lower_count {g : MarkTree.Tree W} {a b : V g} (less : level g a < level g b) :
    (lowerSites g a).card < (lowerSites g b).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hi).2).trans less⟩
  · intro equal
    have inside : a ∈ lowerSites g b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,less⟩
    rw [←equal] at inside
    exact (lt_irrefl _) (Finset.mem_filter.mp inside).2

private theorem reverseTree {g : MarkTree.Tree W} {x y : V g} {w : W} (e : treeEdge g x w y) : treeEdge g y w x := by
  have reverse : ∀ {g : MarkTree.Tree W} {i j : Site g} {v}, TreeUpper.Edge i v j → TreeUpper.Edge j v i := by
    intro g i j v ed
    induction ed with
    | left _ ih => exact ih.left
    | right _ ih => exact ih.right
    | forward => exact .backward _ _ _
    | backward => exact .forward _ _ _
  exact reverse e

/-- At a strict decrease start a new minimax proof below the old threshold.
Until then every edge lies in the viable equal-level plateau. -/
theorem descending {g : MarkTree.Tree W} (hasMark : ∃ q : Site g, mark q) (x : V g) :
    ∃ q, marked g q ∧ Path (Good g) x q := by
  have mm := tree_minimax g hasMark
  obtain ⟨q,mq,route⟩ := (mm x (level g x)).mp le_rfl
  have scan : ∀ {u v}, Path (Below (treeEdge g) (level g x)) u v →
      level g u = level g x → marked g v → ∃ z, marked g z ∧ Path (Good g) u z := by
    intro u v path
    induction path with
    | nil => exact fun _ mv => ⟨_,mv,.nil _⟩
    | @cons u a v step _ ih =>
      intro same markV
      obtain ⟨w,edge,within⟩ := step
      have next : level g a ≤ level g x :=
        (Bottleneck.edge_upper (edge := treeEdge g) mm (reverseTree edge)).trans (max_le within same.le)
      have good : Good g u a := ⟨w,edge,within.trans_eq same.symm,next.trans_eq same.symm⟩
      rcases lt_or_eq_of_le next with lower | equal
      · obtain ⟨z,mz,rest⟩ := descending hasMark a
        exact ⟨z,mz,.cons good rest⟩
      · obtain ⟨z,mz,rest⟩ := ih equal markV
        exact ⟨z,mz,.cons good rest⟩
  exact scan route rfl mq
termination_by (lowerSites g x).card
decreasing_by apply lower_count; assumption

private theorem rt {A : Type*} {r : A → A → Prop} {x y : A} (p : Path r x y) : ReflTransGen r x y := by
  induction p with
  | nil => exact .refl
  | cons e _ ih => exact .head e ih

/-- Remove repeat vertices inside each viable plateau and stop at the first
mark. The entire arm remains a simple walk of actual descending edges. -/
theorem simple_arm {g : MarkTree.Tree W} (hasMark : ∃ q : Site g, mark q) (x : V g) :
    ∃ q, marked g q ∧ ∃ p : Walk (Good g) x q, p.support.Nodup ∧
      ∀ u ∈ tails p, ¬marked g u := by
  obtain ⟨q,mq,possible⟩ := descending hasMark x
  obtain ⟨p,simple⟩ := NearestMarks.reach_simple (rt possible)
  obtain ⟨z,mz,first,_,clean,avoid⟩ := NearestMarks.first_mark (marked g) p mq simple
  exact ⟨z,mz,first,clean,avoid⟩

/-- Realize every descending arm as a genuine weighted tree walk, bounding
its total by its own hop count times its own starting level. This also
applies to every suffix, by changing the first vertex of the input walk. -/
theorem price {g : MarkTree.Tree W} {x q : V g} (p : Walk (Good g) x q) :
    ∃ s, Route (treeEdge g) x q p.length s ∧ s ≤ p.length*level g x := by
  induction p with
  | nil => exact ⟨0,.nil _,by simp [Walk.length,tails]⟩
  | @cons x y q good p ih =>
    obtain ⟨w,edge,pays,desc⟩ := good
    obtain ⟨s,rest,cost⟩ := ih
    refine ⟨w+s,.cons edge rest,?_⟩
    have nonnegative : (0 : W) ≤ p.length := zero_le
    have bound := add_le_add pays (cost.trans (mul_le_mul_of_nonneg_left desc nonnegative))
    simpa [Walk.length,tails,Nat.cast_add,add_mul,add_comm] using bound

/-- Every simple arm with unmarked interior fits the *actual* input branch
size, without choosing a preferred minimax mark. -/
theorem arm_hops {g : MarkTree.Tree W} {k : Nat} (small : NearestMarks.BranchesSmall g k)
    {x q : V g} (p : Walk (Good g) x q) (simple : p.support.Nodup)
    (avoid : ∀ u ∈ tails p, ¬marked g u) : p.length ≤ k := by
  classical
  let f := (number g).symm
  by_cases empty : tails p = []
  · simp [Walk.length,empty]
  · have initial := NearestMarks.first_tail p (List.getLast_mem empty)
    have sub : (tails p).toFinset.image f ⊆ NearestMarks.deleted (f x) := by
      intro i mem
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
      have inPath := List.mem_toFinset.mp hy
      have chain := NearestMarks.tail_component (marked g) p avoid inPath
      have inc : ReflTransGen (fun i j : Site g => (∃ w,TreeUpper.Edge i w j) ∧ ¬mark i ∧ ¬mark j) (f x) (f y) :=
        chain.lift f (fun _ _ edge => by obtain ⟨w,original,_,_⟩ := edge.1; exact ⟨⟨w,original⟩,edge.2⟩)
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (NearestMarks.sites_complete _),avoid y inPath,inc⟩
    have nd := (List.nodup_append.mp ((NearestMarks.tails_support p) ▸ simple)).1
    rw [Walk.length,←List.toFinset_card_of_nodup nd,←Finset.card_image_of_injective _ f.injective]
    exact (Finset.card_le_card sub).trans (small _ (avoid x initial))

/-- The program's additive upper bound is dominated by the actual length
of a simple descending arm with at most the branch cap in edges. -/
theorem dominates_arm {g : MarkTree.Tree W} (hm : ∃ q : Site g, mark q) {k : Nat}
    (small : NearestMarks.BranchesSmall g k) (x : V g) :
    ∃ q, marked g q ∧ ∃ p : Walk (Good g) x q, p.support.Nodup ∧
      (∀ u ∈ tails p, ¬marked g u) ∧ p.length ≤ k ∧
      ∃ s, Route (treeEdge g) x q p.length s ∧ upper g x ≤ s ∧ s ≤ p.length*level g x := by
  obtain ⟨q,mq,p,simple,avoid⟩ := simple_arm hm x
  obtain ⟨s,route,priced⟩ := price p
  have lifted := route.lift (number g).symm (fun h => h)
  obtain ⟨_,U,_,hU,_,_,_,_,least⟩ := TreeUpper.attained_pair ((number g).symm x) hm
  refine ⟨q,mq,p,simple,avoid,arm_hops small p simple avoid,s,route,?_,priced⟩
  simpa [upper,hU] using (least _ mq).trans (TreeUpper.distance_lower lifted)

end
end UndirectedSSSP.MarkArms
