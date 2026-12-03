import SSSP.OutputChecker

/-! Kernel-reduced concrete checks with a zero cycle, parallel edges, and an
unreachable vertex carrying a zero self-loop. -/
namespace UndirectedSSSP.OutputExamples
open UndirectedSSSP.Hardening (Length)
open UndirectedSSSP.OutputChecker

local instance : Length Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  total := Nat.le_total
  nonneg := Nat.zero_le
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  add_mono := Nat.add_le_add
  cancel := Nat.le_of_add_le_add_right

def fixture : Arrays 5 8 Nat :=
  { edges := #v[⟨0,1,0⟩, ⟨1,2,0⟩, ⟨2,0,0⟩, ⟨2,3,5⟩,
                   ⟨1,3,5⟩, ⟨4,4,0⟩, ⟨1,3,5⟩, ⟨0,3,8⟩]
    labels := #v[some 0,some 0,some 0,some 5,none]
    parents := #v[none,some (0,0),some (1,1),some (1,4),none]
    ranks := #v[0,1,2,3,0] }

example : check fixture 0 = true := by decide
example : tests fixture 0 = 13 := by decide

/-- A more expensive original incidence exists but is not tight. -/
def expensive : Arrays 5 8 Nat :=
  {fixture with parents := fixture.parents.set 3 (some (0,7))}

example : check expensive 0 = false := by decide

/-- This ID is a real edge of weight five with the wrong parent endpoint. -/
def wrongID : Arrays 5 8 Nat :=
  {fixture with parents := fixture.parents.set 3 (some (1,3))}

example : check wrongID 0 = false := by decide

/-- A cycle of zero-weight parent arcs is caught by the discovery ranks. -/
def zeroCycle : Arrays 5 8 Nat :=
  {fixture with parents := fixture.parents.set 1 (some (2,1))}

example : check zeroCycle 0 = false := by decide

example : UndirectedSSSP.OriginalOutput.IsDistance fixture.graph 0 3 5 :=
  (exact_when_true fixture 0 3 5 (by decide) (by decide)).1

example : ¬ UndirectedSSSP.OriginalOutput.Reachable fixture.graph 0 4 :=
  ((sound fixture 0 (by decide)).unreachable_iff 4).mp (by decide)

end UndirectedSSSP.OutputExamples
