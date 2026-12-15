# Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals

Yilin Liu

Gives deterministic $O(n^{1.8340})$-time algorithms for 3SUM and min-plus convolution on arbitrary real inputs. The 3SUM algorithm returns a witnessing triple when one exists, including for the single-list variant with distinct positions. The convolution algorithm returns every minimum and the least index attaining it. Both algorithms use sparse modular listing and require only copying, addition and comparison on real registers.

[Full catalogue](../../CONTENTS.md) · [BibTeX for latest edition](https://hexagonmath.org/api/bibtex/2612.02029v1) · [Verification](../../verification/3sum-min-plus-convolution/)

## Editions

| Edition | Deposited | PDF | Source | Hexagon | Source archive |
| --- | --- | --- | --- | --- | --- |
| **v1** | 2026-12-14 | [PDF](v1/paper.pdf) | [TeX](v1/source/main.tex) | [2612.02029v1](https://hexagonmath.org/2612.02029v1) | [ZIP](https://hexagonmath.org/src/2612.02029v1) |

## Build

Run the command from the matching source directory.

- [`v1/source/`](v1/source/) — `latexmk -pdf -outdir=build main.tex`

The published manuscript and its source archive are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
