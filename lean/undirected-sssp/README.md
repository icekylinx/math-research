# Lean proofs for undirected shortest paths

This formalization accompanies Yilin Liu's [*Four Iterated Logarithms for Undirected Shortest Paths*](../../preprints/undirected-shortest-paths/). The checked solvers compute exact distances and return original-edge predecessor witnesses on undirected multigraphs with nonnegative real edge lengths. The end-to-end time bound of Theorem 1.1, $O(m + n\log^{(4)} n)$, remains open in Lean.

## Main theorems

In [NativeCopiedRounds.lean](real/NativeCopiedRounds.lean), the unit-block solver takes the original edge list, a source vertex and a real comparison operation. The following theorems hold for every such input.

| Declaration | Statement |
| --- | --- |
| `NativeCopiedRounds.solve_checked` | The output passes the original-graph checker. |
| `NativeCopiedRounds.solve_exact` | Every finite label is a shortest distance, witnessed by a walk using the returned predecessor edges. |
| `NativeCopiedRounds.solve_unreachable` | A vertex has no distance label exactly when it is unreachable from the source. |
| `NativeCopiedRounds.labels_eq_reference` | The complete label vector agrees with the reference solution. |

[NativeReference.lean](real/NativeReference.lean) gives a second verified solver. The core [OutputChecker.lean](SSSP/OutputChecker.lean) and [OutputSpecification.lean](SSSP/OutputSpecification.lean) specify how the returned labels and original edges certify a solution.

The [mixed executor](real/NativeRetainedMixedSolve.lean) proves `solve_checked` for every input, source and natural-number limit, given real comparison. The [quoted executor](real/NativeRetainedQuotedSolve.lean) proves the corresponding result for a service forest supplied with a routing certificate.

## Reproduce the checks

Both packages pin Lean 4.36.0. The core uses Std, and the real-weight package pins Mathlib v4.36.0. Run these commands from this directory with the pinned toolchain on `PATH`.

```sh
lake build
lake env lean Check.lean
lake env lean Audit.lean

cd real
# Optional: download precompiled Mathlib dependencies.
awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u | xargs lake exe cache get
lake build
lake build +SSSP:olean
lake env lean Check.lean
lake env lean Audit.lean
```

The audits inspect the transitive axioms of every public declaration in the `SSSP` and `UndirectedSSSP` namespaces. They allow only `propext`, `Quot.sound` and `Classical.choice`. The [development snapshot](https://github.com/icekylinx/math-research/tree/9887ae213cc6f771b8e97d91fa75989d9ec5d497/lean/undirected-sssp) preserves the full earlier proof map, notes and unfinished modules.
