import NativeSubatomClockMeetings

/-! Apply the arbitrary-threshold cycle theorem directly to an
edge followed by a return path. Every occurrence in this lifted
walk belongs to the same actual root; both zero-length and direct
return paths are included. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockCircuit
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomPhysicalForest (Branch)
open NativeSubatomMergeEdges (real)
open Bottleneck (Path)
variable {A : Type*} {R : A→A→Prop}

def prepend (x : A) (f : Nat→A) : Nat→A
  | 0 => x
  | i+1 => f i

theorem traversal {x y : A} (p : Path R x y) : ∃N,∃f : Nat→A,f 0=x ∧ f N=y ∧ ∀i<N,R (f i) (f (i+1)) := by
  induction p with
  | nil a => exact ⟨0,fun _ => a,rfl,rfl,fun _ no => (Nat.not_lt_zero _ no).elim⟩
  | @cons a b c edge _ ih =>
    obtain ⟨N,f,first,last,all⟩ := ih
    refine ⟨N+1,prepend a f,rfl,last,?_⟩
    rintro (_|i) inside
    · change R a (f 0)
      exact first.symm ▸ edge
    · exact all i (by omega)

variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "T" => Branch es conn s j
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "near" => NativeSubatomThresholdCycles.Near es conn s j
local notation "hop" => NativeSubatomThresholdCycles.Hop es conn s j

def Step (t : T) (u : ℝ≥0) (a b : Fin (4*n)) := hop t u a b ∧ real a∈t.leaves ∧ real b∈t.leaves

theorem circuit (t : T) (mem : t∈F) (u : ℝ≥0) (a b : Fin (4*n)) (edge : Step es conn s j t u a b) (back : Path (Step es conn s j t u) b a) :
    near t u a b := by
  obtain ⟨N,f,first,last,steps⟩ := traversal back
  let v := prepend a f
  have ongoing (i : Nat) (hi : i<N+1) : Step es conn s j t u (v i) (v (i+1)) := by
    cases i with
    | zero => change Step es conn s j t u a (f 0);exact first.symm ▸ edge
    | succ i => exact steps i (by omega)
  have inside (i : Nat) (hi : i≤N+1) : real (v i)∈t.leaves := by
    rcases lt_or_eq_of_le hi with small|rfl
    · exact (ongoing i small).2.1
    · change real (f N)∈t.leaves
      rw [last];exact edge.2.1
  have close : v (N+1)=v 0 := last
  have result := NativeSubatomThresholdCycles.loop es conn s j t (NativeSubatomThresholdCycles.root es conn s j t mem) u v (N+1) close inside (fun i hi => (ongoing i hi).1) 1 (by omega)
  change near t u a (f 0) at result
  exact first ▸ result

end UndirectedSSSP.NativeSubatomClockCircuit
