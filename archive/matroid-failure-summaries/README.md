# Exact matroid failure summaries

For a fixed weighted order on a matroid with at most one failure label per item, retain original elements that preserve the ranks of all ordered prefixes after any allowed failure. For two failures, the sharp worst-case size is $3r$ through rank three and 13 at rank four. For rank-two oracle matroids, the exact canonical union takes $O(N+h^2)$ independence queries for $N$ elements and a budget of $h$ failed labels. A matching lower bound holds when $N\ge h+3$.

| Draft | Proof |
| --- | --- |
| [Two-Failure Prefix Summaries in Oracle Matroids](two-failure-paper.pdf) | [Profile bounds and sharp cases](manuscripts/two-failure-oracle-prefix-bounds.md) · [Rank-four obstruction](manuscripts/weighted-oracle-two-failure-obstruction.md) |
| [Rank-Adaptive Failure Summaries in Oracle Matroids](rank-adaptive-paper.pdf) | [Fixed rank-loss contraction](manuscripts/rank-loss-contraction-for-prefix-summaries.md) · [Optimal rank-two queries](manuscripts/optimal-rank-two-prefix-oracle-construction.md) |

Supporting proofs give the [weighted oracle construction](manuscripts/weighted-oracle-prefix-fpt-construction.md) and the [represented-matroid bound](manuscripts/sharp-represented-matroid-failure-summaries.md).

## Reproduce the finite checks

From this directory, use Python 3 with its standard library. The checks compare the constructions against independently enumerated small matroids, surviving prefix ranks, and the explicit obstruction.

```sh
python3 -B verify/check_summaries.py
python3 -B verify/check_weighted_obstruction.py
python3 -B verify/check_weighted_prefix.py
python3 -B verify/check_single_replacement.py
python3 -B verify/check_rank_loss_contraction.py
python3 -B verify/check_rank_two_prefix.py
```

The original source, attribution, and supporting material are recorded in the [legacy draft folder](https://github.com/icekylinx/algorithm-frontier/tree/77140c264e7cc9e7d2853a7cc86c76f4a7ad7d28/problems/matroid-failure-summaries).
