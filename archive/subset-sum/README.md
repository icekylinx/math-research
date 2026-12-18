# Faster deterministic Subset Sum

The deterministic algorithm decides whether a subset of signed binary integers sums to a given target. When a solution exists, it returns the selected input indices.

[Draft](problems/subset-sum-fast-deterministic/) · [PDF](problems/subset-sum-fast-deterministic/paper.pdf) · [Proof](problems/subset-sum-fast-deterministic/proof.md) · [Verification](problems/subset-sum-fast-deterministic/verify/)

Run the verification commands from this directory. To build the PDF, run the following command twice.

```sh
pdflatex -jobname=subset-sum '\def\AFGeneratedPath{problems/subset-sum-fast-deterministic}\input{problems/subset-sum-fast-deterministic/paper.tex}'
```

The draft files are preserved from the [original repository snapshot](https://github.com/icekylinx/algorithm-frontier/tree/77140c264e7cc9e7d2853a7cc86c76f4a7ad7d28). See the [license](LICENSE) and [notice](NOTICE), as well as the attribution notes in the draft directory.
