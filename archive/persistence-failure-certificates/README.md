# Exact persistent homology under correlated failures

For one supplied filtration and coefficient field, a deterministic construction retains a set of original top simplices and the full lower skeleton. For a $p$-dimensional complex with $N$ top simplices and top boundary rank $r$, the number retained is at most $\min\{N,r\binom{h+a+b}{a+b}\}$, where $h$ bounds failed labels, $a$ bounds labels per vertex, and $b$ bounds additional labels per top simplex. The induced maps preserve persistence in degrees at most $p-1$ after every allowed failure.

- [Main proof](proof.md)
- [Exact incidence and persistence summaries](manuscripts/correlated-fault-boundary-and-persistence-sparsifiers.md)
- [Construction from the actual feature rank](manuscripts/feature-rank-construction.md)
- [General-incidence realization](incidence-realization.md)

## Reproduce the finite checks

From this directory, use Python 3 with its standard library. The checks compare the [feature-rank implementation](reference/feature_summary.py) and [general-incidence implementation](reference/incidence.py) against direct calculations of surviving prefix spans over the rationals and supplied prime fields.

```sh
python3 -B verify/check_feature_construction.py
python3 -B verify/check_incidence.py
```

The original source, attribution, and bibliography are recorded in the [legacy draft folder](https://github.com/icekylinx/algorithm-frontier/tree/77140c264e7cc9e7d2853a7cc86c76f4a7ad7d28/problems/persistence-failure-certificates).
