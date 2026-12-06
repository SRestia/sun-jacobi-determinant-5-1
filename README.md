# Sun’s Conjecture 5.1(ii) and (iii) on truncated Jacobi-symbol determinants

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887312.svg)](https://doi.org/10.5281/zenodo.24887312)

[English paper (PDF)](paper/sun-5-1.pdf) · [LaTeX](paper/sun-5-1.tex) · Preprint: [doi:10.5281/zenodo.24887312](https://doi.org/10.5281/zenodo.24887312) · [中文说明](README.zh.md) · [中文证明](docs/proof.zh.md) · [Lean 4 proof](Sun51.lean) · [Reproduction instructions](BUILD.md)

For an odd integer $n>1$, let $D_n$ be the determinant of the matrix with entries given by the Jacobi symbols $\left(\frac{(j+k)(j+2k)}{n}\right)$ for $2\le j,k\le n-2$. The empty determinant at $n=3$ equals one. This working paper proves both of the following claims from Zhi-Wei Sun’s Conjecture 5.1. [Original paper, v8](https://arxiv.org/abs/2405.03626v8)

| Part | Condition | Conclusion |
| --- | --- | --- |
| (ii) | $n\equiv3\pmod 4$ | $D_n$ is divisible by $\varphi(n)/2$. |
| (iii) | $n\equiv3\pmod 8$ | $D_n=(\varphi(n)/2)x^2$ for some integer $x$. |

For example, $D_{11}=125=5\cdot5^2$. For composite $n\equiv3\pmod4$ the determinant vanishes, as follows from the kernel arguments of Guo Li and Xiaojun Yan, who proved part (i). At a prime, the proof factors the determinant into two principal minors indexed by nonzero squares. The character identity under $t\mapsto2/t$ controls the symmetry of both factors. [Li and Yan](https://arxiv.org/abs/2608.08509v2) · [Related work and search scope](verification/literature.md)

**Formal verification.** The Lean declarations `Sun51.sun_conj_5_1_ii` and `Sun51.sun_conj_5_1_iii` each take a natural number and its stated congruence as inputs. The proof constructs all intermediate results in Lean and mathlib. [Kernel audit and finite checks](verification/README.md)

Shuo Zhang coordinated and publishes this AI-assisted working paper. GPT suggested the initial block decomposition and the strategy of extracting square factors. Claude developed the proof and the Lean formalization. GPT reviewed the mathematics and prepared the English exposition. External peer review is pending.
