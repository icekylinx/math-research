# Lean development for undirected shortest paths

This project accompanies [Four Iterated Logarithms for Undirected Shortest Paths](../../preprints/undirected-shortest-paths/). See [MODULES.md](MODULES.md) for the proof map, the main declarations, and the remaining work on Theorem 1.1.

The core package uses Lean 4.36.0 and Std. The `real/` package uses Lean 4.36.0 and Mathlib v4.36.0 with a locked dependency manifest.

[`NativeCopiedRounds.solve`](real/NativeCopiedRounds.lean) constructs a verified schedule for every input and executes it through the indexed, copy-addressed forest. Its unit block makes every positive-quotient vertex hard. For a quotient of size `h`, the measured executor opens `h(h+1)` singleton roots and fires exactly one callback in each. For `e` positive quotient edges, the physical register keeps exactly `2e(h+1)²` forward rows. The resulting tree uses original edge IDs. [`NativeReference.solve_checked`](real/NativeReference.lean) gives the earlier single-root solver. Theorem 1.1 requires a grouped scheduler with four-iterated-logarithmic vertex work.

## Current grouped execution

[`NativeRetainedMixedSolve.solve_checked`](real/NativeRetainedMixedSolve.lean) proves original-input output-checker correctness for a normalized, body-selected forest with retained raw and pending banks and actual mixed physical itineraries. [`NativeRetainedQuotedSolve.solve_checked`](real/NativeRetainedQuotedSolve.lean) provides the corresponding result for any prepared family of certified original-graph quotes. The retained executor preserves the exact ordered opened records and final book of the proved chronological execution.

The retained quoted runner prepares its root jobs and split slots from one numbered handle stream. The all-depth failed-probe bound uses the actual generated physical programs and a partition of their adjacent quote/unit bills into physical packets and connecting joins. The local service, assigned-LCA builder, and warm traversal now have additional correctness and work bounds listed in [MODULES.md](MODULES.md). Theorem 1.1's `O(m + n log^(4) n)` time bound still requires the global weighted bill, the production first adjustment, and the combined execution ledger.

## Build and audit

Run from this directory with the pinned Lean toolchain available through Elan or on `PATH`.

```sh
lake build
lake env lean Check.lean
lake env lean Audit.lean

cd real
lake build
lake env lean Check.lean
lake env lean Audit.lean
```

For a faster first build, run this command in `real/` to fetch the Mathlib cache for its imports.

```sh
awk '/^import Mathlib\./ { print $2 }' ./*.lean | sort -u | xargs lake exe cache get
```

The two `Check.lean` files report the axioms of representative declarations. The two `Audit.lean` files inspect the transitive axioms of the public project declarations. The allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`.
