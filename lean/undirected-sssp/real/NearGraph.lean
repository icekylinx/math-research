import NearestMarks
import SSSP.MultiBox

/-! A numbered weighted input graph, a marked MST on its original vertices,
and the computed enclosure and strict-component handles used by nearest marks. -/
namespace UndirectedSSSP.NearGraph
open UndirectedSSSP.MarkTree
open UndirectedSSSP.TreeUpper (W)
open UndirectedSSSP.Bottleneck (Path Below Minimax)
open UndirectedSSSP.NearestMarks (BranchesSmall)
open Relation (ReflTransGen)

noncomputable section

def split (l r : MarkTree.Tree W) (w : W) : Site (.join l w r) ≃ Site l ⊕ Site r where
  toFun | .left x => .inl x | .right x => .inr x
  invFun | .inl x => .left x | .inr x => .right x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def joinIndex (m n : Nat) : Fin m ⊕ Fin n ≃ Fin (m+n) where
  toFun := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
  invFun := Fin.addCases (motive := fun _ => Fin m ⊕ Fin n) Sum.inl Sum.inr
  left_inv x := by cases x <;> simp
  right_inv x := by induction x using Fin.addCases <;> simp

/-- Original vertex IDs are deterministic finite integers, in input tree order. -/
def number : (g : MarkTree.Tree W) → Site g ≃ Fin (vertices g)
  | .vertex m => {
      toFun := fun _ => ⟨0,by simp [vertices]⟩, invFun := fun _ => .vertex m,
      left_inv := fun x => by cases x; rfl,
      right_inv := fun x => by apply Fin.ext; change 0 = x.val; have h : x.val < 1 := x.isLt; omega }
  | .join l w r => (split l r w).trans ((Equiv.sumCongr (number l) (number r)).trans (joinIndex _ _))

abbrev V (g : MarkTree.Tree W) := Fin (vertices g)
abbrev E (g : MarkTree.Tree W) := Kruskal.Edge (V g) W

def marked (g : MarkTree.Tree W) (x : V g) := mark ((number g).symm x)
def treeEdge (g : MarkTree.Tree W) (x : V g) (w : W) (y : V g) :=
  TreeUpper.Edge ((number g).symm x) w ((number g).symm y)

def level (g : MarkTree.Tree W) (x : V g) : W :=
  (TreeUpper.get ((number g).symm x) (MarkTree.solve 0 g)).getD 0

def upper (g : MarkTree.Tree W) (x : V g) : W :=
  (TreeUpper.get ((number g).symm x) (TreeUpper.solve g)).getD 0

theorem levels {g : MarkTree.Tree W} (hasMark : ∃ q : Site g, mark q) {k : Nat}
    (small : BranchesSmall g k) (x : V g) :
    level g x ≤ upper g x ∧ upper g x ≤ k * level g x := by
  obtain ⟨b,U,hb,hU,ordered,bound⟩ := NearestMarks.enclosure small ((number g).symm x) hasMark
  simpa [level,upper,hb,hU] using And.intro ordered bound

private theorem toPath {A : Type*} {p : A → A → Prop} {x y : A} (h : ReflTransGen p x y) : Path p x y := by
  induction h with
  | refl => exact .nil _
  | tail _ e ih => exact ih.append (.cons e (.nil _))

private theorem toRelation {A : Type*} {p : A → A → Prop} {x y : A} (h : Path p x y) : ReflTransGen p x y := by
  induction h with
  | nil => exact .refl
  | cons e _ ih => exact .head e ih

private theorem mapPath {A B : Type*} {p : A → A → Prop} {p' : B → B → Prop} (f : A → B)
    (map : ∀ {x y}, p x y → p' (f x) (f y)) {x y : A} (h : Path p x y) : Path p' (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (map e) ih

theorem tree_minimax (g : MarkTree.Tree W) (hasMark : ∃ q : Site g, mark q) :
    Minimax (treeEdge g) (marked g) (level g) := by
  intro x a
  obtain ⟨b,_,hb,_,_,_,_,_,_⟩ := TreeUpper.attained_pair ((number g).symm x) hasMark
  have h := (TreeUpper.paired_prices ((number g).symm x) a).1
  rw [hb] at h
  change (Option.getD _ 0) ≤ a ↔ _
  rw [hb]
  change b ≤ a ↔ _
  rw [show b ≤ a ↔ _ from h]
  constructor
  · rintro ⟨q,mq,pq⟩
    have r := toPath ((connected_walk _ _).mp ((TreeUpper.peak_iff _ _ _).mp pq))
    refine ⟨number g q,by simpa [marked] using mq,?_⟩
    have p := mapPath (p' := Below (treeEdge g) a) (number g) (fun {u v} e => by
      obtain ⟨w,edge,within⟩ := NearestMarks.edgeAt_price e
      exact ⟨w,by simpa [treeEdge] using edge,within⟩) r
    simpa using p
  · rintro ⟨q,mq,path⟩
    refine ⟨(number g).symm q,mq,(TreeUpper.peak_iff _ _ _).mpr ((connected_walk _ _).mpr ?_)⟩
    exact toRelation (mapPath (number g).symm (fun ⟨_,e,h⟩ => NearestMarks.price_edgeAt e h) path)

/-- The tree is a literal rooted representation of a spanning tree of the
input, with the usual bottleneck replacement for every original edge. -/
structure MSTInput (g : MarkTree.Tree W) (es : List (E g)) : Prop where
  included : ∀ {x w y}, treeEdge g x w y → Kruskal.edges es x w y
  replacement : ∀ {x w y}, Kruskal.edges es x w y → Path (Below (treeEdge g) w) x y

/-- The replacement law follows from the actual Kruskal stream whenever the
rooted tree represents its retained incidences on the numbered vertices. -/
theorem from_kruskal (g : MarkTree.Tree W) (es : List (E g))
    (represents : ∀ {x w y}, treeEdge g x w y ↔ Kruskal.edges (Kruskal.forest es) x w y) : MSTInput g es := by
  refine ⟨fun e => Kruskal.lift_edges (Kruskal.forest_in_input es) (represents.mp e),?_⟩
  intro x w y e
  have p := (Kruskal.threshold_forest es w x y).mp (.cons ⟨w,e,le_rfl⟩ (.nil _))
  exact p.mono (fun ⟨w,h,within⟩ => ⟨w,represents.mpr h,within⟩)

theorem original_minimax {g : MarkTree.Tree W} {es : List (E g)} (mst : MSTInput g es)
    (hasMark : ∃ q : Site g, mark q) : Minimax (Kruskal.edges es) (marked g) (level g) :=
  Bottleneck.full_minimax mst.included mst.replacement (tree_minimax g hasMark)

/-- Original adjacency records, including both incidences for each unmodified
input edge. Parallel input entries retain all their possible weights. -/
def adj {g : MarkTree.Tree W} (es : List (E g)) (x : V g) : List (V g × W) :=
  es.flatMap (fun e => (if x = e.x then [(e.y,e.cost)] else []) ++
    (if x = e.y then [(e.x,e.cost)] else []))

theorem adj_spec {g : MarkTree.Tree W} {es : List (E g)} {x y : V g} {w : W} :
    (y,w) ∈ adj es x ↔ Kruskal.edges es x w y := by
  simp only [adj,List.mem_flatMap,List.mem_append,Kruskal.edges]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  by_cases hx : x = e.x <;> by_cases hy : x = e.y <;>
    simp [hx,hy,Prod.ext_iff,and_comm,and_left_comm] <;> tauto

/-- The raw edge list for the original graph's strict components. -/
def light {g : MarkTree.Tree W} (b : V g → W) (es : List (E g)) : List (E g) :=
  es.filter (fun e => decide (e.cost < max (b e.x) (b e.y)))

/-- Every record gives an integer component name by the same deterministic
union program, regardless of edge ordering or parallel input occurrences. -/
def components {n : Nat} (es : List (Kruskal.Edge (Fin n) W)) : Fin n → Fin n :=
  (Kruskal.run Kruskal.empty es).name

def atom {g : MarkTree.Tree W} (es : List (E g)) : V g → V g := components (light (level g) es)

private theorem accept_preserves {n : Nat} (s : Kruskal.State (Fin n) W) (e : Kruskal.Edge (Fin n) W)
    {x y} (h : s.name x = s.name y) : (Kruskal.accept s e).name x = (Kruskal.accept s e).name y := by
  unfold Kruskal.accept
  split
  · exact h
  · simp only [Kruskal.merge,h]

private theorem stream_preserves {n : Nat} (s : Kruskal.State (Fin n) W) (xs : List (Kruskal.Edge (Fin n) W))
    {x y} (h : s.name x = s.name y) : (Kruskal.run s xs).name x = (Kruskal.run s xs).name y := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih => exact ih _ (accept_preserves s e h)

private theorem stream_joins {n : Nat} (s : Kruskal.State (Fin n) W) (xs : List (Kruskal.Edge (Fin n) W))
    (e : Kruskal.Edge (Fin n) W) (mem : e ∈ xs) : (Kruskal.run s xs).name e.x = (Kruskal.run s xs).name e.y := by
  induction xs generalizing s with
  | nil => cases mem
  | cons f xs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact stream_preserves (Kruskal.accept s e) xs (Kruskal.joined s e)
    · exact ih _ later

theorem components_join {n : Nat} {es : List (Kruskal.Edge (Fin n) W)} {x y : Fin n} {w : W}
    (e : Kruskal.edges es x w y) : components es x = components es y := by
  obtain ⟨edge,mem,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := e
  · exact stream_joins Kruskal.empty es edge mem
  · exact (stream_joins Kruskal.empty es edge mem).symm

theorem light_spec {g : MarkTree.Tree W} {es : List (E g)} {b : V g → W} {x y : V g} {w : W} :
    Kruskal.edges (light b es) x w y ↔ Kruskal.edges es x w y ∧ w < max (b x) (b y) := by
  constructor
  · rintro ⟨e,mem,rfl,eq⟩
    obtain ⟨inside,ok⟩ := List.mem_filter.mp mem
    refine ⟨⟨e,inside,rfl,eq⟩,?_⟩
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact of_decide_eq_true ok
    · rw [max_comm]; exact of_decide_eq_true ok
  · rintro ⟨⟨e,mem,rfl,eq⟩,ok⟩
    refine ⟨e,List.mem_filter.mpr ⟨mem,?_⟩,rfl,eq⟩
    apply decide_eq_true
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ok
    · rwa [max_comm]

/-- Every true crossing between *computed* atoms costs at least both
endpoint levels. It therefore dominates the h/4 predecessor overshoot. -/
theorem crossing_floor {g : MarkTree.Tree W} {es : List (E g)} {x y : V g} {w : W}
    (e : (y,w) ∈ adj es x) (separate : atom es x ≠ atom es y) :
    max (level g x) (level g y) ≤ w := by
  apply le_of_not_gt
  exact fun short => separate (components_join (light_spec.mpr ⟨adj_spec.mp e,short⟩))

end
end UndirectedSSSP.NearGraph
