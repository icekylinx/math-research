# Lean development for undirected shortest paths

This project accompanies [Four Iterated Logarithms for Undirected Shortest Paths](../../preprints/undirected-shortest-paths/). See [MODULES.md](MODULES.md) for the proof map, the main declarations, and the remaining work on Theorem 1.1.

The core package uses Lean 4.36.0 and Std. The `real/` package uses Lean 4.36.0 and Mathlib v4.36.0 with a locked dependency manifest.

[`NativeCopiedRounds.solve`](real/NativeCopiedRounds.lean) constructs a verified schedule for every input and executes it through the indexed, copy-addressed forest. Its unit block makes every positive-quotient vertex hard. For a quotient of size `h`, the measured executor opens `h(h+1)` singleton roots and fires exactly one callback in each. For `e` positive quotient edges, the physical register keeps exactly `2e(h+1)²` forward rows. The resulting tree uses original edge IDs. [`NativeReference.solve_checked`](real/NativeReference.lean) gives the earlier single-root solver. Theorem 1.1 requires a grouped scheduler with four-iterated-logarithmic vertex work.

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
