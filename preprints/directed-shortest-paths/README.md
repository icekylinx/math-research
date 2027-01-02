# Single-source shortest paths with arbitrary real weights

Yilin Liu

For directed graphs with arbitrary real weights, a Las Vegas algorithm computes single-source shortest paths or returns a reachable negative cycle in $O(n+m\log^3 n)$ time, improving to $O(m\log n)$ when $m=\Omega(n^2)$. Both bounds hold in expectation and with high probability. A deterministic algorithm runs in almost-linear time at every density.

[Abstract](https://if.gripe/research/directed-shortest-paths/) · [All preprints](../../CONTENTS.md) · [BibTeX](https://hexagonmath.org/api/bibtex/2612.13142v1)

## Editions

| Edition | Deposited | PDF | Source | Hexagon | Source archive |
| --- | --- | --- | --- | --- | --- |
| **v1** | 2026-12-31 | [PDF](v1/paper.pdf) | [TeX](v1/source/main.tex) | [2612.13142v1](https://hexagonmath.org/2612.13142v1) | [ZIP](https://hexagonmath.org/src/2612.13142v1) |

## Build

Run the command from the matching source directory.

- [`v1/source/`](v1/source/) — `latexmk -pdf -outdir=build main.tex`

The published manuscript and its source archive are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
