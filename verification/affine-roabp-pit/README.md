# Verification for Black-box identity testing for affine orbits of read-once oblivious algebraic branching programs

[Paper](../../preprints/affine-roabp-pit/) · [Hexagon 2611.00634v1](https://hexagonmath.org/2611.00634v1)

Eight supplementary finite-instance checks cover algebraic identities and constructions used in the paper, including coordinate transfer, Frobenius lifting, digit symbols, and direction grids.

Run from the repository root with Python assertions enabled.

```sh
python3 -m pip install sympy==1.14.0
for check in preprints/affine-roabp-pit/v1/source/anc/check_*.py; do
  python3 "$check" || exit
done
```
