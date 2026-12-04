import NativeCheapSiblingOrder

/-! Order sparse projected planning graphs. Isolated shadow-only slots
need no artificial planning name. Disjoint sibling graphs may share one
linear-size DFS workspace and one traversal. -/
namespace UndirectedSSSP.NativeProjectedOrder
open NativeCheapSiblingOrder (CheapRow indexed)
open ShadowCompiler (Input Geometry identify quotientArc)
open NativeSCCDFS (Edge)
open NativeMergeHierarchy (Acyclic)
open Bottleneck (Path)
variable {n b c k : Nat} {C D : Type*} [DecidableEq C] [LinearOrder D]

theorem acyclic (p : Input n b C D) (geo : Geometry p) (cut : D)
    (place : Fin n → Option (Fin c)) (rows : List (CheapRow n c D))
    (sound : ∀e∈rows,e.old∈p.rows ∧ e.old.cost<cut ∧ place e.old.tail=some e.tail ∧
      place e.old.head=some e.head ∧ e.tail≠e.head)
    (classes : ∀x y i j,place x=some i → place y=some j →
      (i=j ↔ identify p cut x=identify p cut y)) : Acyclic (indexed rows false) := by
  have arc {i j : Fin c} (edge : Edge (indexed rows false) i j) :
      ∃e∈rows,e.tail=i ∧ e.head=j := by
    obtain ⟨e,mem,a,z⟩ := (NativeCheapSiblingOrder.indexed_exact _ false _ _).mp edge
    exact ⟨e,mem,a,z⟩
  have path {i j : Fin c} (steps : Path (Edge (indexed rows false)) i j) :
      ∀x y,place x=some i → place y=some j →
        Path (quotientArc p cut) (identify p cut x) (identify p cut y) := by
    induction steps with
    | nil =>
      intro x y a z
      have equal := (classes x y _ _ a z).mp rfl
      rw [equal]
      exact .nil _
    | cons edge _ ih =>
      intro x y a z
      obtain ⟨e,mem,rfl,rfl⟩ := arc edge
      obtain ⟨original,cheap,left,right,_⟩ := sound e mem
      have equal := (classes e.old.tail x _ _ left a).mp rfl
      exact .cons ⟨e.old,original,cheap,equal,rfl⟩ (ih e.old.head y right z)
  intro i j edge back
  obtain ⟨e,mem,rfl,rfl⟩ := arc edge
  obtain ⟨original,cheap,left,right,different⟩ := sound e mem
  have forward : quotientArc p cut (identify p cut e.old.tail) (identify p cut e.old.head) :=
    ⟨e.old,original,cheap,rfl,rfl⟩
  exact different ((classes _ _ _ _ left right).mpr
    (ShadowCompiler.acyclic p geo cut forward (path back e.old.head e.old.tail right left)))

def group (owner : Fin c → Fin k) (rows : List (CheapRow n c D)) (g : Fin k) :=
  rows.filter (fun e => decide (owner e.tail=g))

omit [LinearOrder D] in
theorem group_arc (owner : Fin c → Fin k) (rows : List (CheapRow n c D)) (g : Fin k) (x y : Fin c) :
    Edge (indexed (group owner rows g) false) x y ↔ Edge (indexed rows false) x y ∧ owner x=g := by
  rw [NativeCheapSiblingOrder.indexed_exact,NativeCheapSiblingOrder.indexed_exact]
  simp only [group,List.mem_filter,decide_eq_true_eq,NativeCheapSiblingOrder.tail,
    NativeCheapSiblingOrder.head,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨e,⟨mem,belongs⟩,rfl,rfl⟩
    exact ⟨⟨e,mem,rfl,rfl⟩,belongs⟩
  · rintro ⟨⟨e,mem,rfl,rfl⟩,belongs⟩
    exact ⟨e,⟨mem,belongs⟩,rfl,rfl⟩

omit [LinearOrder D] in
theorem together (owner : Fin c → Fin k) (rows : List (CheapRow n c D))
    (same : ∀e∈rows,owner e.tail=owner e.head)
    (local_ : ∀g,Acyclic (indexed (group owner rows g) false)) : Acyclic (indexed rows false) := by
  have one {x y : Fin c} (edge : Edge (indexed rows false) x y) : owner x=owner y := by
    obtain ⟨e,mem,a,z⟩ := (NativeCheapSiblingOrder.indexed_exact _ false _ _).mp edge
    change e.tail=x at a
    change e.head=y at z
    exact a ▸ z ▸ same e mem
  have kept {x y : Fin c} (steps : Path (Edge (indexed rows false)) x y) (g : Fin k) (atX : owner x=g) :
      Path (Edge (indexed (group owner rows g) false)) x y := by
    induction steps with
    | nil => exact .nil _
    | cons edge _ ih =>
      exact .cons ((group_arc owner rows g _ _).mpr ⟨edge,atX⟩) (ih ((one edge).symm.trans atX))
  intro x y edge back
  exact local_ (owner x) x y ((group_arc owner rows _ x y).mpr ⟨edge,rfl⟩)
    (kept back (owner x) (one edge).symm)

def order (rows : List (CheapRow n c D)) (dag : Acyclic (indexed rows false)) :=
  NativeMergeHierarchy.siblingSites (indexed rows false) (indexed rows true)
    (NativeCheapSiblingOrder.transpose rows) dag

omit [LinearOrder D] in
theorem forward (rows : List (CheapRow n c D)) (dag : Acyclic (indexed rows false))
    (e : CheapRow n c D) (mem : e∈rows) (i j : Fin c)
    (a : e.tail=(order rows dag).get i) (z : e.head=(order rows dag).get j) : i<j := by
  apply NativeMergeHierarchy.siblingSites_forward (NativeCheapSiblingOrder.transpose rows) dag
  exact (NativeCheapSiblingOrder.indexed_exact _ false _ _).mpr ⟨e,mem,a,z⟩

end UndirectedSSSP.NativeProjectedOrder
