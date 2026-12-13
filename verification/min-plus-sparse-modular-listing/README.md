# Verification for Min-plus products via sparse modular listing

[Paper](../../preprints/min-plus-sparse-modular-listing/) · [Hexagon 2612.01673v1](https://hexagonmath.org/2612.01673v1)

Run the published checks from the repository root using Python 3.10 or later with assertions enabled.

```sh
cd preprints/min-plus-sparse-modular-listing/v1/source
python3 anc/verify.py
```

[verify.py](../../preprints/min-plus-sparse-modular-listing/v1/source/anc/verify.py) reads [parameters.json](../../preprints/min-plus-sparse-modular-listing/v1/source/anc/parameters.json) and checks the rate bounds using the Python standard library. It checks 672 endpoint inequalities for a single chart and 17,916 costs across 42 profiles for simultaneous charts. A successful run ends with

```text
Integer 2.8543, Las Vegas real 2.8543, deterministic real 2.8549.
PASS
```
