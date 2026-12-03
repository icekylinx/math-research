import BandContraction
import Kruskal

/-! Canonical component labels for the contraction of short original edges.
A stream of endpoint unions realizes exactly the threshold path relation.
The computed labels instantiate the additive band lifting theorem. -/
namespace UndirectedSSSP.ThresholdComponents
open scoped NNReal
open Bottleneck (Path)
open OriginalSSSP (Edges Graph)
variable {V : Type*} [DecidableEq V]

def names (edges : List (V × V)) : V → V :=
  match edges with
  | [] => id
  | (u,v)::es => Kruskal.merge (names es) u v

def arc (es : List (V × V)) (x y : V) := (x,y)∈es ∨ (y,x)∈es

theorem edge_names {es : List (V × V)} {x y : V} (e : arc es x y) :
    names es x = names es y := by
  induction es with
  | nil => simp [arc] at e
  | cons p es ih =>
    obtain ⟨u,v⟩ := p
    have old {a b : V} (h : arc es a b) (eq : names es a=names es b) :
        names ((u,v)::es) a=names ((u,v)::es) b := by simp [names,Kruskal.merge,eq]
    have self : names ((u,v)::es) u=names ((u,v)::es) v := by
      simp [names,Kruskal.merge]
    rcases e with xy | yx
    · rcases List.mem_cons.mp xy with same | earlier
      · cases same; exact self
      · exact old (.inl earlier) (ih (.inl earlier))
    · rcases List.mem_cons.mp yx with same | earlier
      · cases same; exact self.symm
      · exact old (.inr earlier) (ih (.inr earlier))

theorem equal_path (es : List (V × V)) (x y : V) (eq : names es x=names es y) :
    Path (arc es) x y := by
  induction es generalizing x y with
  | nil => change x=y at eq; subst y; exact .nil _
  | cons p es ih =>
    obtain ⟨u,v⟩ := p
    have old {a b : V} (eq : names es a=names es b) : Path (arc ((u,v)::es)) a b :=
      (ih a b eq).mono (fun h => h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    have uv : Path (arc ((u,v)::es)) u v := .cons (.inl List.mem_cons_self) (.nil _)
    have vu : Path (arc ((u,v)::es)) v u := .cons (.inr List.mem_cons_self) (.nil _)
    change Kruskal.merge (names es) u v x=Kruskal.merge (names es) u v y at eq
    by_cases a : names es x = names es v <;> by_cases b : names es y = names es v
    · exact old (a.trans b.symm)
    · simp [Kruskal.merge,a,b] at eq
      exact ((old a).append vu).append (old eq)
    · simp [Kruskal.merge,a,b] at eq
      exact ((old eq).append uv).append (old b.symm)
    · exact old (by simpa [Kruskal.merge,a,b] using eq)

theorem components_iff (es : List (V × V)) (x y : V) :
    names es x=names es y ↔ Path (arc es) x y := by
  refine ⟨equal_path es x y,?_⟩
  intro p
  induction p with
  | nil => rfl
  | cons e _ ih => exact (edge_names e).trans ih

variable {n m : Nat}

noncomputable def cheap (es : Edges n m) (tau : ℝ≥0) : List (Fin n × Fin n) :=
  ((List.finRange m).filter (fun i => decide ((es.get i).weight<tau))).map
    (fun i => ((es.get i).left,(es.get i).right))

noncomputable def label (es : Edges n m) (tau : ℝ≥0) := names (cheap es tau)

theorem cheap_iff (es : Edges n m) (tau : ℝ≥0) (x y : Fin n) :
    arc (cheap es tau) x y ↔ ∃ i w, OriginalOutput.Incident (Graph es) i x w y ∧ w<tau := by
  have single (a b : Fin n) : (a,b)∈cheap es tau ↔
      ∃ i : Fin m, (es.get i).left=a ∧ (es.get i).right=b ∧ (es.get i).weight<tau := by
    constructor
    · intro h
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
      obtain ⟨l,r⟩ := Prod.mk.inj eq
      exact ⟨i,l,r,of_decide_eq_true (List.mem_filter.mp hi).2⟩
    · rintro ⟨i,l,r,w⟩
      exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true w⟩,
        Prod.ext l r⟩
  constructor
  · rintro (left | right)
    · obtain ⟨i,l,r,w⟩ := (single _ _).mp left
      exact ⟨i,_,⟨_,rfl,rfl,.inl ⟨l,r⟩⟩,w⟩
    · obtain ⟨i,l,r,w⟩ := (single _ _).mp right
      exact ⟨i,_,⟨_,rfl,rfl,.inr ⟨l,r⟩⟩,w⟩
  · rintro ⟨i,w,⟨e,found,price,l | r⟩,small⟩
    all_goals have ee : es.get i=e := Option.some.inj found
    all_goals subst e; subst w
    · exact .inl ((single _ _).mpr ⟨i,l.1,l.2,small⟩)
    · exact .inr ((single _ _).mpr ⟨i,r.1,r.2,small⟩)

theorem connected (es : Edges n m) (tau : ℝ≥0) {x y : Fin n}
    (eq : label es tau x=label es tau y) :
    Path (BandContraction.small (Graph es) (label es tau) tau) x y := by
  apply (equal_path (cheap es tau) _ _ eq).mono
  intro u v edge
  obtain ⟨id,w,inc,lt⟩ := (cheap_iff _ _ _ _).mp edge
  exact ⟨edge_names edge,id,w,inc,lt.le⟩

def quotient (es : Edges n m) (q : Fin n → Fin n) : Edges n m :=
  es.map (fun e => ⟨q e.left,q e.right,e.weight⟩)

theorem project_eq (es : Edges n m) (q : Fin n → Fin n) :
    Graph (quotient es q)=ZeroContraction.projected q (Graph es) := by
  funext i
  simp [Graph, quotient, ZeroContraction.projected, Vector.get]
  exact ⟨rfl, rfl, rfl⟩

theorem distortion (es : Edges n m) (tau : ℝ≥0) (s v : Fin n) {c : ℝ≥0}
    (finite : OriginalSSSP.labels (quotient es (label es tau)) (label es tau s) (label es tau v)=some c) :
    ∃ d, OriginalSSSP.labels es s v=some d ∧ c≤d ∧ d≤c+n*tau := by
  let q := label es tau
  let gs := quotient es q
  have good := OriginalSSSP.valid gs (q s)
  rw [project_eq] at good
  obtain ⟨z,path,bound⟩ := BandContraction.lifted_optimum (g := Graph es) (q := q) (tau := tau)
    (fun _ _ eq => connected es tau eq) s v _ good finite
  obtain ⟨d,result,low⟩ := OriginalSSSP.reachable_label path
  have lifted := ZeroContraction.project_walk q (OriginalSSSP.exact_label result).1
  rw [←project_eq] at lifted
  exact ⟨d,result,(OriginalSSSP.exact_label finite).2 _ lifted,
    low.trans (by simpa using bound)⟩


def strictEdge (g : OriginalOutput.Graph V ℝ≥0 I) (a : ℝ≥0) (x y : V) :=
  ∃ i w, OriginalOutput.Incident g i x w y ∧ w<a

theorem component_strict {es : Edges n m} {tau a : ℝ≥0} (scale : tau<a) {x y : Fin n}
    (same : label es tau x=label es tau y) : Path (strictEdge (Graph es) a) x y :=
  (connected es tau same).mono (fun ⟨_,i,w,e,h⟩ => ⟨i,w,e,h.trans_lt scale⟩)

theorem cheap_lift {es : Edges n m} {tau a : ℝ≥0} (scale : tau<a) {s : Fin n}
    {v : Fin n} {w : ℝ≥0}
    (p : OriginalOutput.OriginalWalk (ZeroContraction.projected (label es tau) (Graph es)) (label es tau s) v w)
    (short : w<a) :
    ∀ y, label es tau y=v → Path (strictEdge (Graph es) a) s y := by
  induction p with
  | nil => exact fun y hy => component_strict scale hy.symm
  | @snoc x y d edgeWeight i _ inc _ ih =>
    intro z hz
    obtain ⟨u,v,hu,hv,old⟩ := ZeroContraction.lift_edge (Graph es) (label es tau) inc
    have before : d<a := (le_add_of_nonneg_right zero_le).trans_lt short
    have weight : edgeWeight<a := (le_add_of_nonneg_left zero_le).trans_lt short
    exact (ih before u hu).append (.cons ⟨i,edgeWeight,old,weight⟩
      (component_strict scale (hv.trans hz.symm)))

theorem band_bounds (es : Edges n m) (tau a : ℝ≥0) (s v : Fin n) {c : ℝ≥0}
    (scale : tau<a) (mass : n*tau≤a)
    (bottleneck : ¬Path (strictEdge (Graph es) a) s v)
    (finite : OriginalSSSP.labels (quotient es (label es tau)) (label es tau s) (label es tau v)=some c) :
    ∃ d, OriginalSSSP.labels es s v=some d ∧ a≤c ∧ c≤d ∧ d≤c+a := by
  obtain ⟨d,result,lo,hi⟩ := distortion es tau s v finite
  have ge : a≤c := by
    by_contra! below
    obtain ⟨p,_⟩ := OriginalSSSP.exact_label finite
    rw [project_eq] at p
    exact bottleneck (cheap_lift scale p below v rfl)
  exact ⟨d,result,ge,lo,hi.trans (add_le_add (le_refl c) mass)⟩

end UndirectedSSSP.ThresholdComponents
