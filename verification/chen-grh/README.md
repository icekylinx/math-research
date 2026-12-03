# Verification for Chen's theorem for every even integer under GRH

[Paper](../../preprints/chen-grh/) · [Hexagon 2612.00047v1](https://hexagonmath.org/2612.00047v1)

Recomputes the finite, middle and ray estimates used in the paper’s sieve argument. The calculation uses Dirichlet GRH through the paper’s analytic results and takes the cited finite verification of binary Goldbach as an input.

Run from the repository root with Python assertions enabled.

```sh
python3 -m pip install numpy==2.3.5 mpmath==1.3.0
python3 preprints/chen-grh/v1/source/anc/verify.py
```
