# Verification for Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals

[Paper](../../preprints/3sum-min-plus-convolution/) · [Hexagon 2612.02029v1](https://hexagonmath.org/2612.02029v1)

Run the published checks from the repository root on Linux with Python 3.11 or later, assertions enabled, and `g++` with C++17 support.

```sh
cd preprints/3sum-min-plus-convolution/v1/source
python3 anc/verify.py
```

[verify.py](../../preprints/3sum-min-plus-convolution/v1/source/anc/verify.py) checks the exponent bounds and the six geometric subdivisions in Appendix F. It compiles the embedded C++ kernels in a temporary directory. The six subdivisions have 871 polynomial leaves and 63,483 angular leaves in total. A successful full run ends with

```text
Exact nominal rate 183399743/100000000
PASS 1.8340
```

Use `python3 anc/verify.py --rates` for a shorter check that skips the six subdivisions. Set `PARALLEL` to control the number of worker processes.
