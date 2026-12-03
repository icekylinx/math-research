import Bottleneck

/-! A deterministic reference spanning forest on a stream of ordered edges.
The stored component labels support insertion and the proof of the cut rule. -/
namespace UndirectedSSSP.Kruskal
open UndirectedSSSP.Bottleneck
variable {V : Type u} {W : Type v} [DecidableEq V] [LinearOrder W]

structure Edge (V : Type u) (W : Type v) where
  x : V
  cost : W
  y : V

local notation "E" => Edge V W

def edges (es : List (E)) (x : V) (w : W) (y : V) : Prop :=
  ∃ e ∈ es, w = e.cost ∧ ((x = e.x ∧ y = e.y) ∨ (x = e.y ∧ y = e.x))

structure State (V : Type u) (W : Type v) where
  name : V → V
  kept : List (Edge V W)

def empty : State V W := ⟨id, []⟩

def merge (f : V → V) (x y z : V) : V := if f z = f y then f x else f z

def accept (s : State V W) (e : E) : State V W :=
  if s.name e.x = s.name e.y then s
  else ⟨merge s.name e.x e.y,e :: s.kept⟩

def run (s : State V W) (es : List E) : State V W := es.foldl accept s

omit [LinearOrder W] in
theorem subset_accept (s : State V W) (e : E) : s.kept ⊆ (accept s e).kept := by
  intro v hv
  unfold accept
  split
  · exact hv
  · exact List.mem_cons_of_mem _ hv

omit [LinearOrder W] in
theorem subset_run (s : State V W) (es : List E) : s.kept ⊆ (run s es).kept := by
  induction es generalizing s with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun _ h => ih (accept s e) (subset_accept s e h)

omit [DecidableEq V] [LinearOrder W] in
theorem lift_edges {xs ys : List E} (h : xs ⊆ ys) {x : V} {w : W} {y : V}
    (e : edges xs x w y) : edges ys x w y := by
  obtain ⟨v,hv,hs,ht⟩ := e
  exact ⟨v,h hv,hs,ht⟩

def Linked (a : W) (s : State V W) : Prop :=
  ∀ x y, s.name x = s.name y → Path (Below (edges s.kept) a) x y

omit [DecidableEq V] in
theorem linked_empty (a : W) : Linked a (empty : State V W) := by
  intro x y h
  change x = y at h
  subst y
  exact .nil _

omit [DecidableEq V] in
theorem linked_mono {a b : W} {s : State V W} (h : Linked a s) (ab : a ≤ b) :
    Linked b s := by
  intro x y eq
  exact (h x y eq).mono (fun ⟨w,e,hv⟩ => ⟨w,e,hv.trans ab⟩)

theorem accept_linked {a : W} {s : State V W} (e : E) (h : Linked a s) (he : e.cost ≤ a) :
    Linked a (accept s e) := by
  by_cases same : s.name e.x = s.name e.y
  · simpa only [accept,if_pos same] using h
  · simp only [accept,if_neg same,Linked]
    intro i j eq
    have old : ∀ {u v}, s.name u = s.name v → Path (Below (edges (e :: s.kept)) a) u v :=
      fun {u v} hEq => (h u v hEq).mono
        (fun ⟨w,ed,hw⟩ => ⟨w,lift_edges (List.subset_cons_self _ _) ed,hw⟩)
    have xy : Below (edges (e :: s.kept)) a e.x e.y :=
      ⟨e.cost,⟨e,List.mem_cons_self,rfl,.inl ⟨rfl,rfl⟩⟩,he⟩
    have yx : Below (edges (e :: s.kept)) a e.y e.x :=
      ⟨e.cost,⟨e,List.mem_cons_self,rfl,.inr ⟨rfl,rfl⟩⟩,he⟩
    change merge s.name e.x e.y i = merge s.name e.x e.y j at eq
    by_cases hi : s.name i = s.name e.y <;> by_cases hj : s.name j = s.name e.y
    · exact old (hi.trans hj.symm)
    · simp only [merge,if_pos hi,if_neg hj] at eq
      exact (old hi).append (.cons yx (old eq))
    · simp only [merge,if_neg hi,if_pos hj] at eq
      exact (old eq).append (.cons xy (old hj.symm))
    · simp only [merge,if_neg hi,if_neg hj] at eq
      exact old eq

omit [LinearOrder W] in
theorem joined (s : State V W) (e : E) :
    (accept s e).name e.x = (accept s e).name e.y := by
  by_cases h : s.name e.x = s.name e.y <;> simp [accept,h,merge]

/-- An increasing stream priced above the starting components. -/
theorem certificates {a : W} (s : State V W) (es : List E)
    (low : ∀ e ∈ es, a ≤ e.cost)
    (sorted : es.Pairwise (fun e f => e.cost ≤ f.cost)) (hs : Linked a s) :
    ∀ e ∈ es, Path (Below (edges (run s es).kept) e.cost) e.x e.y := by
  induction es generalizing a s with
  | nil => simp
  | cons f es ih =>
    have hpair := List.pairwise_cons.mp sorted
    have hl := accept_linked f (linked_mono hs (low f List.mem_cons_self)) (le_refl _)
    intro e he
    rcases List.mem_cons.mp he with rfl | older
    · exact (hl e.x e.y (joined s e)).mono
        (fun ⟨w,ed,hw⟩ => ⟨w,lift_edges (subset_run (accept s e) es) ed,hw⟩)
    · exact ih (accept s f) hpair.1 hpair.2 hl e older

def ordered (es : List E) := es.mergeSort (fun x y => decide (x.cost ≤ y.cost))

def forest (es : List E) := (run empty (ordered es)).kept

omit [DecidableEq V] in
theorem sorted (es : List E) : (ordered es).Pairwise (fun e f => e.cost ≤ f.cost) := by
  have h := List.pairwise_mergeSort (le := fun e f : E => decide (e.cost ≤ f.cost))
    (fun i j k x y => by simpa using (of_decide_eq_true x).trans (of_decide_eq_true y))
    (fun i j => by simp [le_total]) es
  simpa [ordered] using h

omit [LinearOrder W] in
theorem run_origin (s : State V W) (es : List E) :
    ∀ f ∈ (run s es).kept, f ∈ s.kept ∨ f ∈ es := by
  induction es generalizing s with
  | nil => exact fun f h => Or.inl h
  | cons e es ih =>
    intro f h
    rcases ih (accept s e) f h with h | h
    · unfold accept at h
      split at h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem forest_in_input (es : List E) : forest es ⊆ es := by
  intro f h
  rcases run_origin empty (ordered es) f h with hempty | hsort
  · cases hempty
  · exact List.mem_mergeSort.mp hsort

theorem path_for_edge (es : List E) {e : E} (h : e ∈ es) :
    Path (Below (edges (forest es)) e.cost) e.x e.y := by
  have hi : e ∈ ordered es := List.mem_mergeSort.mpr h
  have ho := sorted es
  unfold forest
  cases hs : ordered es with
  | nil => simp [hs] at hi
  | cons f fs =>
    rw [hs] at hi ho
    have low : ∀ k ∈ f :: fs, f.cost ≤ k.cost := by
      intro k hk
      rcases List.mem_cons.mp hk with eq | hk
      · simp [eq]
      · exact (List.pairwise_cons.mp ho).1 k hk
    exact certificates empty _ low ho (linked_empty _) e hi

omit [DecidableEq V] [LinearOrder W] in
theorem reverse_incidence {es : List E} {x : V} {w : W} {y : V} (he : edges es x w y) :
    edges es y w x := by
  obtain ⟨e,inList,cost,h | h⟩ := he
  · exact ⟨e,inList,cost,.inr h.symm⟩
  · exact ⟨e,inList,cost,.inl h.symm⟩

omit [DecidableEq V] [LinearOrder W] in
theorem reverse_path {r : V → V → Prop} (symm : ∀ {x y}, r x y → r y x)
    {x y : V} (p : Path r x y) : Path r y x := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons (symm e) (.nil _))

theorem threshold_forest (es : List E) (a : W) (x y : V) :
    Path (Below (edges es) a) x y ↔ Path (Below (edges (forest es)) a) x y := by
  apply threshold_equivalence (lift_edges (forest_in_input es))
  rintro i w j ⟨e,hm,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact path_for_edge es hm
  · exact reverse_path (fun ⟨v,ed,hv⟩ => ⟨v,reverse_incidence ed,hv⟩) (path_for_edge es hm)

omit [DecidableEq V] in
theorem path_crosses {s : V → Bool} {r : V → V → Prop} {x y : V}
    (p : Path r x y) (hx : s x = true) (hy : s y = false) :
    ∃ i j, s i = true ∧ s j = false ∧ r i j := by
  induction p with
  | nil => simp [hx] at hy
  | @cons i j k edge p ih =>
    cases h : s j with
    | true => exact ih h hy
    | false => exact ⟨i,j,hx,h,edge⟩

/-- A strictly cheapest crossing input record is in this same fixed forest.
Applying this to the ordered pair (edge weight, edge identifier) is the
safe-edge rule at each truncated Prim extraction. -/
theorem cheapest_cut (es : List E) {e : E} (h : e ∈ es) (side : V → Bool)
    (hx : side e.x = true) (hy : side e.y = false)
    (least : ∀ f ∈ es, side f.x ≠ side f.y → f.cost ≤ e.cost → f = e) :
    e ∈ forest es := by
  obtain ⟨i,j,li,rj,price,⟨f,hf,eq,ori⟩,lower⟩ :=
    path_crosses (path_for_edge es h) hx hy
  have hcross : side f.x ≠ side f.y := by
    rcases ori with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp_all
  exact least f (forest_in_input es hf) hcross (eq ▸ lower) ▸ hf

end UndirectedSSSP.Kruskal
