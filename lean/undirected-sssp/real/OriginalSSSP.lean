import Mathlib.Data.List.Nodup
import FiniteMetric
import Discovery
import SSSP.OutputChecker

/-! From a finite array of original undirected real-weight edges to exact
labels and a tree of named original edges. Depth-first discovery along tight
incidences handles zero-weight cycles and parallel copies. -/
namespace UndirectedSSSP.OriginalSSSP
open scoped NNReal
open OriginalOutput (OriginalWalk Incident Valid)
open Discovery (Record)
variable {n m : Nat}
abbrev Edges (n m : Nat) := Vector (OriginalOutput.Edge (Fin n) ℝ≥0) m
abbrev Site := Fin n
abbrev Graph (es : Edges n m) : OriginalOutput.Graph (Fin n) ℝ≥0 (Fin m) := fun i => some (es.get i)

def endings (e : OriginalOutput.Edge (Fin n) ℝ≥0) (x : Fin n) : List (Fin n) :=
  (if e.left=x then [e.right] else []) ++ (if e.right=x then [e.left] else [])

theorem endings_iff (e : OriginalOutput.Edge (Fin n) ℝ≥0) (x y : Fin n) :
    y ∈ endings e x ↔ (e.left=x ∧ e.right=y) ∨ (e.left=y ∧ e.right=x) := by
  unfold endings
  by_cases l : e.left=x <;> by_cases r : e.right=x <;> simp [l,r,eq_comm,and_left_comm,and_comm]

def row (es : Edges n m) (x : Fin n) : List (Fin n × Fin m) :=
  (List.finRange m).flatMap fun id => (endings (es.get id) x).map (fun y => (y,id))

theorem row_iff (es : Edges n m) (x y : Fin n) (id : Fin m) :
    (y,id) ∈ row es x ↔ Incident (Graph es) id x (es.get id).weight y := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hj
    cases Prod.mk.inj he with
    | intro sites ids =>
      subst u
      subst j
      exact ⟨es.get id,rfl,rfl,(endings_iff _ _ _).mp hu⟩
  · rintro ⟨e,he,_,h⟩
    have : es.get id = e := Option.some.inj he
    subst e
    exact List.mem_flatMap.mpr ⟨id,FiniteMetric.member_range id,
      List.mem_map.mpr ⟨y,(endings_iff _ _ _).mpr h,rfl⟩⟩

def adj (es : Edges n m) : FiniteMetric.Graph n :=
  fun x => (row es x).map (fun z => (z.1,(es.get z.2).weight))

theorem adj_iff (es : Edges n m) (x y : Fin n) (w : ℝ≥0) :
    SingleSource.edge (adj es) x w y ↔ ∃ id, Incident (Graph es) id x w y := by
  constructor
  · intro h
    obtain ⟨⟨u,i⟩,hu,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨i,(row_iff _ _ _ _).mp hu⟩
  · rintro ⟨i,e,he,hw,orientation⟩
    have : es.get i = e := Option.some.inj he
    subst e
    subst w
    exact List.mem_map.mpr ⟨(y,i),(row_iff _ _ _ _).mpr ⟨_,rfl,rfl,orientation⟩,rfl⟩

theorem walks (es : Edges n m) {s v : Fin n} {p : ℝ≥0} :
    Hardening.Walk (SingleSource.edge (adj es)) s v p ↔ OriginalWalk (Graph es) s v p := by
  constructor
  · intro path
    induction path with
    | nil => exact .nil
    | snoc _ edge ih =>
      obtain ⟨i,e⟩ := (adj_iff _ _ _ _).mp edge
      exact .snoc ih e trivial
  · intro path
    induction path with
    | nil => exact .nil
    | snoc _ edge _ ih => exact .snoc ih ((adj_iff _ _ _ _).mpr ⟨_,edge⟩)

noncomputable abbrev labels (es : Edges n m) (s : Fin n) := FiniteMetric.distances (adj es) s

theorem exact_label {es : Edges n m} {s v : Fin n} {q : ℝ≥0} (here : labels es s v = some q) :
    OriginalOutput.IsDistance (Graph es) s v q := by
  obtain ⟨w,h⟩ := FiniteMetric.finite_exact (adj es) s v here
  exact ⟨(walks _).mp w,fun _ p => h _ ((walks _).mpr p)⟩

theorem reachable_label {es : Edges n m} {s v : Fin n} {q : ℝ≥0} (w : OriginalWalk (Graph es) s v q) :
    ∃ p, labels es s v = some p ∧ p ≤ q := by
  cases h : labels es s v with
  | none => exact ((FiniteMetric.infinity_iff _ _ _).mp h ⟨_,(walks _).mpr w⟩).elim
  | some p => exact ⟨p,rfl,(exact_label h).2 _ w⟩

theorem source_label (es : Edges n m) (s : Fin n) : labels es s s = some 0 := by
  obtain ⟨q,h,small⟩ := reachable_label (es := es) (OriginalOutput.Walk.nil (source := s))
  exact le_antisymm small zero_le ▸ h

theorem bellman {es : Edges n m} {s x y : Fin n} {id : Fin m} {a w : ℝ≥0}
    (inc : Incident (Graph es) id x w y) (h : labels es s x=some a) :
    ∃ b, labels es s y=some b ∧ b ≤ a+w := reachable_label (.snoc (exact_label h).1 inc trivial)

noncomputable def tight (es : Edges n m) (s x : Fin n) : List (Fin n × Fin m) :=
  (row es x).filter fun z => match labels es s x, labels es s z.1 with
    | some a, some b => decide (b=a+(es.get z.2).weight)
    | _,_ => false

theorem tight_iff (es : Edges n m) (s x y : Fin n) (i : Fin m) :
    (y,i) ∈ tight es s x ↔ (y,i) ∈ row es x ∧
      ∃ a, labels es s x=some a ∧ labels es s y=some (a+(es.get i).weight) := by
  unfold tight
  cases hx : labels es s x <;> cases hy : labels es s y <;> simp [hx,hy]

theorem tight_path {es : Edges n m} {s v : Fin n} {q : ℝ≥0}
    (w : OriginalWalk (Graph es) s v q) (hv : labels es s v=some q) :
    Bottleneck.Path (fun x y => ∃ i, (y,i) ∈ tight es s x) s v := by
  induction w with
  | nil => exact .nil _
  | @snoc x y p a i prev inc _ ih =>
    obtain ⟨dp,hp,dp_le⟩ := reachable_label prev
    obtain ⟨dv,hy,b⟩ := bellman inc hp
    have deq : dv=p+a := Option.some.inj (hy.symm.trans hv)
    have le : p ≤ dp := (add_le_add_iff_right a).mp (deq ▸ b)
    have eq : dp=p := le_antisymm dp_le le
    subst dp
    obtain ⟨e,he,weight,ends⟩ := inc
    have ee : es.get i = e := Option.some.inj he
    subst e
    subst a
    have t := (tight_iff es s x y i).mpr ⟨(row_iff _ _ _ _).mpr ⟨_,rfl,rfl,ends⟩,p,hp,hv⟩
    exact (ih hp).append (.cons ⟨i,t⟩ (.nil _))


def root (s : Fin n) : Record (Fin n) (Fin m) := ⟨s,none,0⟩

noncomputable def tree (es : Edges n m) (s : Fin n) :=
  Discovery.run (tight es s) Finset.univ [root s]

theorem root_mem (es : Edges n m) (s : Fin n) : root s ∈ tree es s := by
  unfold tree
  rw [Discovery.run,dif_pos (Finset.mem_univ _)]
  exact List.mem_cons_self

noncomputable def lookup (es : Edges n m) (s v : Fin n) :=
  (tree es s).find? (fun r => decide (r.site=v))

theorem lookup_mem {es : Edges n m} {s : Fin n} {r : Record (Fin n) (Fin m)}
    (h : r ∈ tree es s) : lookup es s r.site = some r := by
  unfold lookup
  cases eq : (tree es s).find? (fun t => decide (t.site=r.site)) with
  | none => exact (List.find?_eq_none.mp eq r h (by simp)).elim
  | some q =>
    have site : q.site=r.site := of_decide_eq_true (List.find?_some (p := fun (t : Record (Fin n) (Fin m)) => decide (t.site=r.site)) eq)
    exact congrArg some (List.inj_on_of_nodup_map (Discovery.unique (tight es s) Finset.univ [root s])
      (List.mem_of_find?_eq_some eq) h site)

theorem discovered {es : Edges n m} {s v : Fin n} {d : ℝ≥0} (hv : labels es s v=some d) :
    v ∈ Discovery.sites (tree es s) := by
  have advance : ∀ {x y : Fin n}, x ∈ Discovery.sites (tree es s) →
      (∃ i, (y,i) ∈ tight es s x) → y ∈ Discovery.sites (tree es s) := by
    intro x y hx ⟨i,step⟩
    obtain ⟨p,hp,site⟩ := List.mem_map.mp hx
    subst x
    exact Discovery.closed (tight es s) Finset.univ [root s] p hp y i step (Finset.mem_univ _)
  have path := tight_path (exact_label hv).1 hv
  have moves {x y : Fin n} (p : Bottleneck.Path (fun a b => ∃ i, (b,i) ∈ tight es s a) x y) :
      x ∈ Discovery.sites (tree es s) → y ∈ Discovery.sites (tree es s) := by
    induction p with
    | nil => exact id
    | cons step _ ih => exact fun hx => ih (advance hx step)
  exact moves path (List.mem_map.mpr ⟨root s,root_mem _ _,rfl⟩)

theorem is_child {es : Edges n m} {s : Fin n} {r : Record (Fin n) (Fin m)}
    (hr : r ∈ tree es s) : r=root s ∨
      ∃ p ∈ tree es s, ∃ i, (r.site,i) ∈ tight es s p.site ∧
        r.parent=some (p.site,i) ∧ r.depth=p.depth+1 := by
  rcases Discovery.provenance (tight es s) Finset.univ [root s] r hr with start | ⟨p,hp,h⟩
  · exact .inl (List.mem_singleton.mp start)
  · obtain ⟨⟨v,i⟩,t,eq⟩ := List.mem_map.mp h
    subst r
    exact .inr ⟨p,hp,i,t,rfl,rfl⟩

theorem has_label {es : Edges n m} {s : Fin n} {r : Record (Fin n) (Fin m)}
    (hr : r ∈ tree es s) : ∃ v, labels es s r.site=some v := by
  rcases is_child hr with rfl | ⟨p,_,i,edge,_,_⟩
  · exact ⟨0,source_label es s⟩
  · obtain ⟨a,_,h⟩ := ((tight_iff _ _ _ _ _).mp edge).2
    exact ⟨_,h⟩

noncomputable def output (es : Edges n m) (s : Fin n) :
    OriginalOutput.Output (Fin n) ℝ≥0 (Fin m) :=
  ⟨labels es s, fun v => (lookup es s v).bind Record.parent,
    fun v => ((lookup es s v).map Record.depth).getD 0⟩

theorem valid (es : Edges n m) (s : Fin n) : Valid (Graph es) s (output es s) := by
  constructor
  · exact source_label _ _
  · have eq := lookup_mem (root_mem es s)
    change (lookup es s (root (m := m) s).site).bind Record.parent=none
    rw [eq]
    rfl
  · intro v empty
    change labels es s v=none at empty
    change (lookup es s v).bind Record.parent=none
    cases eq : lookup es s v with
    | none => rfl
    | some q =>
      obtain ⟨d,h⟩ := has_label (List.mem_of_find?_eq_some eq)
      have site : q.site=v := of_decide_eq_true (List.find?_some (p := fun (t : Record (Fin n) (Fin m)) => decide (t.site=v)) eq)
      rw [site,empty] at h
      contradiction
  · exact fun e h => bellman e h
  · intro v dv nonroot hv
    obtain ⟨r,hr,site⟩ := List.mem_map.mp (discovered (es := es) (s := s) hv)
    subst v
    rcases is_child hr with rfl | ⟨p,hp,i,tightEdge,parent,depth⟩
    · exact (nonroot rfl).elim
    · obtain ⟨inc,a,ha,hy⟩ := (tight_iff _ _ _ _ _).mp tightEdge
      refine ⟨p.site,i,a,(es.get i).weight,?_,(row_iff _ _ _ _).mp inc,ha,
        Option.some.inj (hv.symm.trans hy),?_⟩
      · change (lookup es s r.site).bind Record.parent=some (p.site,i)
        rw [lookup_mem hr]
        exact parent
      · change ((lookup es s p.site).map Record.depth).getD 0 <
          ((lookup es s r.site).map Record.depth).getD 0
        simp [lookup_mem hp,lookup_mem hr,depth]

noncomputable def solve (es : Edges n m) (s : Fin n) : OutputChecker.Arrays n m ℝ≥0 :=
  let o := output es s
  ⟨es,Vector.ofFn o.label,Vector.ofFn o.parent,Vector.ofFn o.rank⟩

theorem solve_valid (es : Edges n m) (s : Fin n) :
    Valid (solve es s).graph s (solve es s).output := by
  have agreement : (solve es s).output = output es s := by
    have ofFn_get {α : Type} (f : Fin n → α) (i : Fin n) :
        (Vector.ofFn f).get i = f i := by
      exact Vector.getElem_ofFn i.isLt
    unfold solve OutputChecker.Arrays.output
    congr <;> funext i <;> exact ofFn_get _ i
  rw [agreement]
  exact valid es s

theorem solve_checked (es : Edges n m) (s : Fin n) : OutputChecker.check (solve es s) s=true :=
  OutputChecker.complete _ _ (solve_valid _ _)

theorem solve_exact (es : Edges n m) (s v : Fin n) {d : ℝ≥0}
    (h : (solve es s).labels.get v=some d) : OriginalOutput.IsDistance (Graph es) s v d ∧
      OriginalOutput.Walk (Graph es) (OriginalOutput.UsesParent (solve es s).output) s v d :=
  ⟨(solve_valid es s).exact h,(solve_valid es s).attained_by_parents h⟩

theorem solve_infinity (es : Edges n m) (s v : Fin n) :
    (solve es s).labels.get v=none ↔ ¬OriginalOutput.Reachable (Graph es) s v :=
  (solve_valid es s).unreachable_iff v

end UndirectedSSSP.OriginalSSSP
