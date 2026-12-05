# Verification for Deterministic low-space Subset Sum

[Paper](../../preprints/deterministic-low-space-subset-sum/) · [Hexagon 2612.00474v1](https://hexagonmath.org/2612.00474v1)

Run the published checks from the repository root using Python 3 with assertions enabled.

```sh
cd preprints/deterministic-low-space-subset-sum/v1/source
python3 anc/check_components.py
python3 anc/verify.py --workers 4
```

`check_components.py` tests the algorithm components and witness recovery. `verify.py` checks the rational inequalities for the time and space bounds. The [published verification record](../../preprints/deterministic-low-space-subset-sum/v1/source/anc/verification.txt) lists the expected counts for each policy row.
