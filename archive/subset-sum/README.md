# Subset Sum drafts

These drafts address exact Subset Sum for arbitrary signed binary inputs. The two decision algorithms also recover the selected input indices.

| Draft | Bound | Materials |
| --- | --- | --- |
| [Deterministic running time](problems/subset-sum-fast-deterministic/) | $C+\mathrm{poly}(n,L)2^{0.495748n}$ time with a fixed startup cost $C$ | [Proof](problems/subset-sum-fast-deterministic/proof.md) · [Draft PDF](problems/subset-sum-fast-deterministic/paper.pdf) · [Verification](problems/subset-sum-fast-deterministic/verify/) |
| [Deterministic writable space](problems/subset-sum-low-space-deterministic/) | $\mathrm{poly}(n,L)2^{0.18261635770550353n}$ writable space at $\mathrm{poly}(n,L)2^{n/2}$ time | [Proof](problems/subset-sum-low-space-deterministic/proof.md) · [Short-range companion](problems/subset-sum-low-space-deterministic/range-branch.md) · [Verification](problems/subset-sum-low-space-deterministic/verify/) |
| [Randomized exact counting](problems/subset-sum-exact-counting/) | $\mathrm{poly}(n,L)2^{0.48986n}$ time with success probability at least $2/3$ | [Proof](problems/subset-sum-exact-counting/proof.md) · [Parameter certificate](problems/subset-sum-exact-counting/parameter-certificate.md) · [Verification](problems/subset-sum-exact-counting/verify/) |

Here $n$ is the number of items and $L$ is the full input length in bits. The counting draft identifies the filtering and alias results it uses in its [source map](problems/subset-sum-exact-counting/sources.md).

Run each draft’s verification commands from this directory. To build the fast-time PDF with pdfLaTeX, run the following command twice.

```sh
pdflatex -jobname=subset-sum '\def\AFGeneratedPath{problems/subset-sum-fast-deterministic}\input{problems/subset-sum-fast-deterministic/paper.tex}'
```

The draft files are preserved from the [original repository snapshot](https://github.com/icekylinx/algorithm-frontier/tree/77140c264e7cc9e7d2853a7cc86c76f4a7ad7d28). See the [license](LICENSE) and [notice](NOTICE), as well as the attribution notes in each draft directory.
