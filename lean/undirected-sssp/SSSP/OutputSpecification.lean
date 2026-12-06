import SSSP.OutputChecker

/-! An exact output specification for comparing independently certified solvers. -/

namespace UndirectedSSSP.OriginalOutput

open UndirectedSSSP.Hardening (Length)

variable {V : Type v} {D : Type u} {Id : Type i} [Length D]
variable {g : Graph V D Id} {s : V} {o : Output V D Id}

/-- A valid output labels every vertex at its attained minimum walk cost. -/
theorem Valid.label_iff_distance (good : Valid g s o)
    (antisymm : ∀ {x y : D}, x ≤ y → y ≤ x → x = y) {v : V} {d : D} :
    o.label v = some d ↔ IsDistance g s v d := by
  refine ⟨good.exact, ?_⟩
  intro shortest
  obtain ⟨other, label, le⟩ := good.bound_every_walk shortest.1
  have eq := antisymm le (shortest.2 other (good.exact label).1)
  simpa only [eq] using label

/-- Different choices of tight tree edges and ranks give the same distance labels. -/
theorem Valid.labels_unique {other : Output V D Id} (first : Valid g s o)
    (second : Valid g s other) (antisymm : ∀ {x y : D}, x ≤ y → y ≤ x → x = y) :
    o.label = other.label := by
  funext v
  cases label : o.label v with
  | none =>
    exact ((second.unreachable_iff v).2 ((first.unreachable_iff v).1 label)).symm
  | some d =>
    exact ((second.label_iff_distance antisymm).2 (first.exact label)).symm

end UndirectedSSSP.OriginalOutput

namespace UndirectedSSSP.OutputChecker

open UndirectedSSSP.Hardening (Length)
open UndirectedSSSP.OriginalOutput

variable {n m : Nat} {D : Type u}
variable [Length D] [DecidableEq D] [DecidableRel (fun (a b : D) => a ≤ b)]

/-- Any two outputs accepted for the same edge vector and source have identical labels. -/
theorem labels_agree (antisymm : ∀ {x y : D}, x ≤ y → y ≤ x → x = y)
    (a b : Arrays n m D) (s : Fin n) (sameEdges : a.edges = b.edges)
    (passedA : check a s = true) (passedB : check b s = true) : a.labels = b.labels := by
  have graphEq : a.graph = b.graph := by
    unfold Arrays.graph
    rw [sameEdges]
  have validB : Valid a.graph s b.output := by
    rw [graphEq]
    exact sound b s passedB
  have agreement := (sound a s passedA).labels_unique validB antisymm
  apply Vector.ext
  intro i hi
  exact congrFun agreement ⟨i, hi⟩

end UndirectedSSSP.OutputChecker
