import NativeRadialSCC

/-! Consecutive chronological records give forward precedence arcs.
A tied pair also gives the reverse arc, so a single linear SCC pass
both coalesces coincident times and orders intercomponent precedences.
The construction preserves all raw handles, including duplicate times. -/
noncomputable section
namespace UndirectedSSSP.NativeTimeCondensation
open scoped NNReal
open NativeRadialEnvelope (Link Directed)
open Bottleneck (Path)
variable {n c : Nat}
set_option quotPrecheck false

def arc (a b : Fin n) : Link n 0 := ⟨a,b,0,.host a⟩

def consecutive (t : Fin n → ℝ≥0) : List (Fin n) → List (Link n 0)
  | a::b::rest => arc a b::(if t a=t b then [arc b a] else [])++consecutive t (b::rest)
  | _ => []

def edges (t : Fin n → ℝ≥0) (chains : Vector (List (Fin n)) c) (cross : List (Fin n × Fin n)) :=
  (List.finRange c).flatMap (fun a => consecutive t (chains.get a))++cross.map (fun p => arc p.1 p.2)

variable (t : Fin n → ℝ≥0) (chains : Vector (List (Fin n)) c) (cross : List (Fin n × Fin n))
local notation "G" => edges t chains cross

def schedule := NativeRadialSCC.components (edges t chains cross)
local notation "label" => (schedule t chains cross).2.owner.get

private theorem inherited (a b : Fin n) (ys : List (Fin n)) {x y : Fin n}
    (e : Directed (consecutive t (b::ys)) x y) : Directed (consecutive t (a::b::ys)) x y := by
  obtain ⟨v,h,one,two⟩ := e
  exact ⟨v,List.mem_cons_of_mem _ (List.mem_append_right _ h),one,two⟩

private theorem forward (a b : Fin n) (ys : List (Fin n)) : Directed (consecutive t (a::b::ys)) a b :=
  ⟨arc a b,List.mem_cons_self,rfl,rfl⟩

private theorem backward (a b : Fin n) (ys : List (Fin n)) (eq : t a=t b) : Directed (consecutive t (a::b::ys)) b a :=
  ⟨arc b a,List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [eq])),rfl,rfl⟩

private theorem head_paths (a : Fin n) (ys : List (Fin n)) (sort : (a::ys).Pairwise (fun x y => t x≤t y)) (v : Fin n) (hit : v∈a::ys) :
    Path (Directed (consecutive t (a::ys))) a v ∧
      (t a=t v → Path (Directed (consecutive t (a::ys))) v a) := by
  induction ys generalizing a with
  | nil =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨.nil _,fun _ => .nil _⟩
  | cons b ys ih =>
    rcases List.mem_cons.mp hit with rfl|rest
    · exact ⟨.nil _,fun _ => .nil _⟩
    obtain ⟨toB,fromB⟩ := ih b (List.pairwise_cons.mp sort).2 rest
    have ab := (List.pairwise_cons.mp sort).1 b List.mem_cons_self
    have bv : t b≤t v := by
      rcases List.mem_cons.mp rest with rfl|inYs
      · rfl
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp sort).2).1 v inYs
    refine ⟨.cons (forward t a b ys) (toB.mono (fun e => inherited t a b ys e)),?_⟩
    intro same
    have ba := le_antisymm ab (bv.trans same.ge)
    have vb := le_antisymm bv (same.ge.trans ab)
    exact ((fromB vb).mono (fun e => inherited t a b ys e)).append (.cons (backward t a b ys ba) (.nil _))

theorem chain_path (xs : List (Fin n)) (sort : xs.Pairwise (fun x y => t x≤t y)) {x y : Fin n} (hx : x∈xs) (hy : y∈xs) (le : t x≤t y) :
    Path (Directed (consecutive t xs)) x y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl|xin
    · exact (head_paths t x xs sort y hy).1
    rcases List.mem_cons.mp hy with rfl|yin
    · exact (head_paths t y xs sort x (List.mem_cons_of_mem _ xin)).2 (le_antisymm ((List.pairwise_cons.mp sort).1 _ xin) le)
    cases xs with
    | nil => contradiction
    | cons b rest =>
      exact (ih (List.pairwise_cons.mp sort).2 xin yin).mono (fun e => inherited t a b rest e)

private theorem local_step (xs : List (Fin n)) (sort : xs.Pairwise (fun x y => t x≤t y)) {e : Link n 0} (h : e∈consecutive t xs) :
    e.tail∈xs ∧ e.head∈xs ∧ t e.tail≤t e.head := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => contradiction
    | cons b rest =>
      rcases List.mem_cons.mp h with rfl|other
      · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,(List.pairwise_cons.mp sort).1 _ List.mem_cons_self⟩
      rcases List.mem_append.mp other with back|later
      · by_cases eq : t a=t b
        · simp only [eq,ite_true,List.mem_singleton] at back
          subst e
          exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,List.mem_cons_self,eq.ge⟩
        · simp [eq] at back
      · obtain ⟨l,r,p⟩ := ih (List.pairwise_cons.mp sort).2 later
        exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r,p⟩

variable (region : Fin n → Fin c)
def Partition := ∀ x j,x∈chains.get j ↔ region x=j
def Increasing := ∀j,(chains.get j).Pairwise (fun x y => t x≤t y)
def Jumps := ∀p∈cross,t p.1<t p.2

private theorem edge_info (mem : Partition chains region) (sorted : Increasing t chains) (strict : Jumps t cross)
    {x y} (edge : Directed (G) x y) : t x<t y ∨ t x=t y ∧ region x=region y := by
  obtain ⟨e,inG,rfl,rfl⟩ := edge
  rcases List.mem_append.mp inG with localEdge|bridge
  · obtain ⟨j,_,found⟩ := List.mem_flatMap.mp localEdge
    obtain ⟨l,r,p⟩ := local_step t _ (sorted j) found
    exact p.lt_or_eq.elim Or.inl (fun eq => .inr ⟨eq,((mem _ j).mp l).trans ((mem _ j).mp r).symm⟩)
  · obtain ⟨p,found,rfl⟩ := List.mem_map.mp bridge
    exact .inl (strict p found)

private theorem path_info (mem : Partition chains region) (sorted : Increasing t chains) (strict : Jumps t cross)
    {x y} (path : Path (Directed (G)) x y) : t x<t y ∨ t x=t y ∧ region x=region y := by
  induction path with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons edge _ ih =>
    rcases edge_info t chains cross region mem sorted strict edge with l|⟨e,a⟩
    · exact .inl (l.trans_le (ih.elim (fun i => i.le) (fun h => h.1.le)))
    rcases ih with r|⟨f,b⟩
    · exact .inl (e.le.trans_lt r)
    · exact .inr ⟨e.trans f,a.trans b⟩

theorem component_path (mem : Partition chains region) (sorted : Increasing t chains) {x y : Fin n}
    (same : region x=region y) (le : t x≤t y) : Path (Directed (G)) x y := by
  have path := chain_path t (chains.get (region y)) (sorted _) ((mem _ _).mpr same) ((mem _ _).mpr rfl) le
  apply path.mono
  rintro a b ⟨e,h,l,r⟩
  exact ⟨e,List.mem_append_left _ (List.mem_flatMap.mpr ⟨region y,FiniteMetric.member_range _,h⟩),l,r⟩

theorem classes (mem : Partition chains region) (sorted : Increasing t chains) (strict : Jumps t cross) (x y : Fin n) :
    label x=label y ↔ region x=region y ∧ t x=t y := by
  rw [show label x=label y ↔ _ from NativeRadialSCC.exact_classes (G) x y]
  constructor
  · rintro ⟨toY,toX⟩
    have f := path_info t chains cross region mem sorted strict toY
    have b := path_info t chains cross region mem sorted strict toX
    rcases f with lt|⟨eq,part⟩
    · exact (lt.not_ge (b.elim (fun h => h.le) (fun h => h.1.le))).elim
    · exact ⟨part,eq⟩
  · rintro ⟨p,eq⟩
    exact ⟨component_path t chains cross region mem sorted p eq.le,component_path t chains cross region mem sorted p.symm eq.ge⟩

private theorem path_order {x y} (path : Path (Directed (G)) x y) : label y≤label x := by
  induction path with
  | nil => exact le_rfl
  | cons e _ ih =>
    obtain ⟨v,h,rfl,rfl⟩ := e
    exact ih.trans ((NativeRadialSCC.valid _).sinkFirst _ h)

theorem before (mem : Partition chains region) (sorted : Increasing t chains) (strict : Jumps t cross) {x y} (path : Path (Directed (G)) x y) (lt : t x<t y) :
    label y<label x := by
  apply lt_of_le_of_ne (path_order t chains cross path)
  exact fun eq => lt.ne ((classes t chains cross region mem sorted strict x y).mp eq.symm).2

private theorem local_count (xs : List (Fin n)) : (consecutive t xs).length≤2*xs.length := by
  induction xs with
  | nil => simp [consecutive]
  | cons a xs ih =>
    cases xs with
    | nil => simp [consecutive]
    | cons b rest =>
      by_cases eq : t a=t b <;> simp only [consecutive,eq,ite_true,ite_false,List.length_cons,List.length_append,List.length_nil] <;>
        simp only [List.length_cons] at ih <;> omega

theorem work : NativeRadialSCC.traversalWork (G)≤4*((List.finRange c).map (fun i => (chains.get i).length)).sum+2*cross.length+6*n := by
  have total (is : List (Fin c)) : (is.flatMap (fun i => consecutive t (chains.get i))).length≤2*(is.map (fun i => (chains.get i).length)).sum := by
    induction is with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      have := local_count t (chains.get a)
      omega
  have cost := NativeRadialSCC.traversalWork_le (G)
  change NativeRadialSCC.traversalWork (G)≤2*((List.finRange c).flatMap (fun a => consecutive t (chains.get a))++cross.map (fun p => arc p.1 p.2)).length+6*n at cost
  simp only [List.length_append,List.length_map] at cost
  have count := total (List.finRange c)
  omega

end UndirectedSSSP.NativeTimeCondensation
