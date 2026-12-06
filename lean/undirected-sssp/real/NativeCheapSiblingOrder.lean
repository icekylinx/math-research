import NativeMergeHierarchy
import ShadowCompiler
import BusinessIndex

/-! Select and order the actual directed planning rows crossing sibling
classes at a strict cut, retaining the planning row at each selected edge. -/
namespace UndirectedSSSP.NativeCheapSiblingOrder

open Bottleneck (Path)
open NativeSCCDFS (Rows Edge)
open ShadowCompiler (Row Input Geometry identify quotientArc)

variable {n b c : Nat} {C D : Type*} [DecidableEq C] [LinearOrder D]

structure Projection (p : Input n b C D) (cut : D) (c : Nat) where
  place : Fin n → Option (Fin c)
  name : Fin c → Sum C (Fin n)
  injective : Function.Injective name
  projects : ∀ x i, place x = some i → identify p cut x = name i

structure CheapRow (n c : Nat) (D : Type*) where
  old : Row (Fin n) D
  tail : Fin c
  head : Fin c

def select (cut : D) (place : Fin n → Option (Fin c))
    (r : Row (Fin n) D) : Option (CheapRow n c D) :=
  if r.cost < cut then
    match place r.tail,place r.head with
    | some x,some y => if x = y then none else some ⟨r,x,y⟩
    | _,_ => none
  else none

def selected (p : Input n b C D) (cut : D) (place : Fin n → Option (Fin c)) :
    List (CheapRow n c D) :=
  p.rows.filterMap (select cut place)

private theorem select_exact (cut : D) (place : Fin n → Option (Fin c))
    (r : Row (Fin n) D) (e : CheapRow n c D) :
    select cut place r = some e ↔ r = e.old ∧ r.cost < cut ∧
      place r.tail = some e.tail ∧ place r.head = some e.head ∧ e.tail ≠ e.head := by
  by_cases cheap : r.cost < cut
  · cases a : place r.tail with
    | none => simp [select,cheap,a]
    | some x =>
      cases z : place r.head with
      | none => simp [select,cheap,a,z]
      | some y =>
        by_cases same : x = y
        · subst y
          cases e
          simp [select,cheap,a,z]
          intro _ hx hy
          exact hx.symm.trans hy
        · cases e
          simp [select,cheap,a,z,same]
          aesop
  · simp [select,cheap]

omit [DecidableEq C] in
theorem selected_exact (p : Input n b C D) (cut : D) (place : Fin n → Option (Fin c))
    (e : CheapRow n c D) : e ∈ selected p cut place ↔ e.old ∈ p.rows ∧ e.old.cost < cut ∧
      place e.old.tail = some e.tail ∧ place e.old.head = some e.head ∧ e.tail ≠ e.head := by
  simp only [selected,List.mem_filterMap,select_exact]
  constructor
  · rintro ⟨r,mem,rfl,rest⟩
    exact ⟨mem,rest⟩
  · rintro ⟨mem,rest⟩
    exact ⟨e.old,mem,rfl,rest⟩

def tail (reverse : Bool) (e : CheapRow n c D) : Fin c := if reverse then e.head else e.tail
def head (reverse : Bool) (e : CheapRow n c D) : Fin c := if reverse then e.tail else e.head

def indexed (rows : List (CheapRow n c D)) (reverse : Bool) : Rows c :=
  let out := BusinessIndex.bucketed (fun e => some (tail reverse e)) rows
  Vector.ofFn (fun i => (out.get i).map (head reverse))

omit [LinearOrder D] in
theorem indexed_exact (rows : List (CheapRow n c D)) (reverse : Bool) (x y : Fin c) :
    Edge (indexed rows reverse) x y ↔ ∃ e∈rows, tail reverse e = x ∧ head reverse e = y := by
  have read : (indexed rows reverse).get x =
      ((BusinessIndex.bucketed (fun e => some (tail reverse e)) rows).get x).map (head reverse) :=
    Vector.getElem_ofFn x.isLt
  change y ∈ (indexed rows reverse).get x ↔ _
  rw [read,BusinessIndex.bucketed_at,List.mem_map]
  simp only [List.mem_filter,decide_eq_true_eq,Option.some.injEq,and_assoc]

omit [LinearOrder D] in
theorem transpose (rows : List (CheapRow n c D)) (x y : Fin c) :
    Edge (indexed rows false) x y ↔ Edge (indexed rows true) y x := by
  rw [indexed_exact,indexed_exact]
  simp [tail,head,and_comm]

theorem acyclic (p : Input n b C D) (geo : Geometry p) (cut : D)
    (proj : Projection p cut c) :
    NativeMergeHierarchy.Acyclic (indexed (selected p cut proj.place) false) := by
  let rows := indexed (selected p cut proj.place) false
  have project {x y : Fin c} (edge : Edge rows x y) :
      quotientArc p cut (proj.name x) (proj.name y) ∧ x ≠ y := by
    obtain ⟨e,mem,tailAt,headAt⟩ := (indexed_exact _ _ _ _).1 edge
    change e.tail = x at tailAt
    change e.head = y at headAt
    obtain ⟨row,cheap,atX,atY,different⟩ := (selected_exact p cut proj.place e).1 mem
    exact ⟨⟨e.old,row,cheap,tailAt ▸ proj.projects _ _ atX,headAt ▸ proj.projects _ _ atY⟩,
      tailAt ▸ headAt ▸ different⟩
  have path {x y : Fin c} (truth : Path (Edge rows) x y) :
      Path (quotientArc p cut) (proj.name x) (proj.name y) := by
    induction truth with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (project e).1 ih
  intro x y edge back
  exact (project edge).2 (proj.injective (ShadowCompiler.acyclic p geo cut (project edge).1 (path back)))

/-- An array containing each supplied sibling class exactly once, with every
retained cheap cross-class planning row pointing forward. -/
def order (p : Input n b C D) (geo : Geometry p) (cut : D) (proj : Projection p cut c) :
    Vector (Fin c) c :=
  let es := selected p cut proj.place
  NativeMergeHierarchy.siblingSites (indexed es false) (indexed es true) (transpose es) (acyclic p geo cut proj)

theorem order_forward (p : Input n b C D) (geo : Geometry p) (cut : D) (proj : Projection p cut c)
    {i j : Fin c} (row : CheapRow n c D) (present : row ∈ selected p cut proj.place)
    (source : row.tail = (order p geo cut proj).get i) (target : row.head = (order p geo cut proj).get j) :
    i < j := by
  apply NativeMergeHierarchy.siblingSites_forward (transpose (selected p cut proj.place)) (acyclic p geo cut proj)
  exact (indexed_exact _ false _ _).2 ⟨row,present,source,target⟩

end UndirectedSSSP.NativeCheapSiblingOrder
