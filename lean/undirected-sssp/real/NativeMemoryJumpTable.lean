import IndexedAffordablePlacement
import Mathlib.Logic.Function.Iterate

/-! Shared ancestor doubling arrays. One vector is stored per doubling
level, using two indexed reads and one write per node. All role queries
reuse these arrays rather than materializing one full path per leaf. -/

namespace UndirectedSSSP.NativeMemoryJumpTable
variable {n : Nat}
abbrev Row (n : Nat) := Vector (Fin n) n

def square (row : Row n) : Row n := row.map row.get

theorem square_get (row : Row n) : (square row).get=row.get ∘ row.get := by
  funext i
  exact Vector.getElem_map ..

def level (row : Row n) : Nat→Row n
  | 0 => row
  | k+1 => level (square row) k

theorem power (row : Row n) (k : Nat) : (level row k).get=row.get^[2^k] := by
  induction k generalizing row with
  | zero => simp [level]
  | succ k ih =>
    rw [level,ih,square_get]
    have twice : row.get ∘ row.get=row.get^[2] := by funext i;rfl
    rw [twice,←Function.iterate_mul,Nat.pow_succ,Nat.mul_comm]

structure Built (n : Nat) where
  rows : Array (Row n)
  reads : Nat
  writes : Nat

def fill (row : Row n) : Nat→Array (Row n)→Built n
  | 0,prior => ⟨prior,0,0⟩
  | k+1,prior =>
    let rest := fill (square row) k (prior.push row)
    ⟨rest.rows,2*n+rest.reads,n+1+rest.writes⟩

def build (row : Row n) (levels : Nat) := fill row levels #[]

theorem rows (row : Row n) (levels : Nat) (prior : Array (Row n)) :
    (fill row levels prior).rows.toList=prior.toList++(List.range levels).map (level row) := by
  induction levels generalizing row prior with
  | zero => simp [fill]
  | succ k ih =>
    simp only [fill,ih,Array.toList_push,List.range_succ_eq_map,List.map_cons,List.map_map,level]
    simp only [List.append_assoc,List.singleton_append]
    rfl

theorem measured (row : Row n) (levels : Nat) (prior : Array (Row n)) :
    (fill row levels prior).reads=2*n*levels ∧
    (fill row levels prior).writes=(n+1)*levels ∧
    (fill row levels prior).rows.size=prior.size+levels := by
  induction levels generalizing row prior with
  | zero => simp [fill]
  | succ k ih =>
    obtain ⟨read,write,size⟩ := ih (square row) (prior.push row)
    simp only [fill,read,write,size,Array.size_push,Nat.mul_succ]
    omega

theorem get (row : Row n) (levels i : Nat) (within : i<levels) :
    (build row levels).rows[i]?=some (level row i) := by
  have stored := congrArg (fun xs : List (Row n) => xs[i]?) (rows row levels #[])
  simpa only [build,Array.getElem?_toList,Array.toList_empty,List.nil_append,List.getElem?_map,
    List.getElem?_range,within,decide_true,ite_true,Option.map_some] using stored

def jump (row : Row n) (table : Built n) (k : Nat) (x : Fin n) :=
  (table.rows[k]?.getD row).get x

theorem indexed (row : Row n) (levels k : Nat) (within : k<levels) (x : Fin n) :
    jump row (build row levels) k x=row.get^[2^k] x := by
  rw [jump,get row levels k within,Option.getD_some,power]

theorem work (row : Row n) (levels : Nat) :
    (build row levels).reads+(build row levels).writes=(3*n+1)*levels ∧
    (build row levels).rows.size=levels := by
  obtain ⟨reads,writes,size⟩ := measured row levels #[]
  constructor
  · change (fill row levels #[]).reads+(fill row levels #[]).writes=_
    rw [reads,writes]
    ring
  · simpa only [build,Array.size_empty,Nat.zero_add] using size

end UndirectedSSSP.NativeMemoryJumpTable
