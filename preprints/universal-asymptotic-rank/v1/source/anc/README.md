# The universal asymptotic rank exponent in every order

The manuscript `main.tex` is self-contained and includes its bibliography. Compile it with pdfLaTeX twice, repeating if the log requests another pass. The arithmetic checks run separately.

## Reproducing the estimates

Use Python 3.10 or later with SymPy. The checks were tested with Python 3.12 and SymPy 1.14. Run the following command in the directory containing `main.tex`.

```sh
python3 anc/verify.py
```

Add `-v` to display the individual results. Keep Python assertions enabled. All checks use exact integer or rational arithmetic, with integer square roots providing bounds on radicals.

| Appendix | Script | Contents |
| --- | --- | --- |
| A | `rows.py` | Row bounds for five entries |
| B | `four.py` | Vertex enumeration and the five sets of fixed projections |
| C | `edges.py` | Polynomial bounds for triangles sharing an edge |
| D.1 | `sevenlow.py` | Endpoint bounds and four cubic discriminants |
| D.2 and D.4 | `upper7.py` | The six light distances and the final affine estimates |
| D.3 | `angles.py` | Angular bounds, derivative estimates and row sums |

## Reading the output

In `four.py`, each margin measures the excess in the coefficient of the heavy radius. In `edges.py`, “small” and “large” distinguish the ranges at or below the angular cutoff and above it. The script checks the full set of indices where the coefficients of the cleared polynomials Delta and Z vanish. These zeros lie on the limiting face x = 0. All other coefficients are positive.

The projection check and the two polynomial checks report lower bounds on the margins, multiplied by one million and rounded down. The manuscript gives the geometric arguments and the analytic reductions to these finite checks.
