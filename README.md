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

## Difficulty in our project

In our project this problem is rated **55/120, layer 3-high**.

**How we score.** The score rates the difficulty of the problem itself, as it stood before it was solved; it is not lowered by later tools (including our own methods) or by how quickly we solved it. It is subjective, with an error of about ±10. One AI model proposes the score and a model from another vendor challenges and adjusts it. The scale runs from 1 to 120 in six layers of 20 points, each split into low, medium and high thirds, with Millennium Prize problems at 120. Effort grows roughly by an order of magnitude per layer. Solved famous problems are placed by their difficulty before they were solved. Calibration points: Elizalde's Conjecture 6.2 ≈ 52 and Chen–Lin's Problem 6.2 ≈ 58.

| Layer | Score | Typical effort | Reference examples |
| --- | --- | --- | --- |
| 1 | 1–20 | Textbook exercises | — |
| 2 | 21–40 | Hours to days for a strong competitor | Hard olympiad problems |
| 3 (low / medium / high) | 41–47 / 48–53 / 54–60 | Weeks to months for a strong PhD student or an expert | Problems posed at the end of papers; problem-column and Kourovka-type problems |
| 4 (low / medium / high) | 61–67 / 68–73 / 74–80 | Months to years for experts, or large computations | R(4,5) = 25; nonexistence of a projective plane of order 10 |
| 5 (low / medium / high) | 81–87 / 88–93 / 94–100 | Open for decades; breakthroughs by top teams | Sensitivity conjecture; four colour theorem; bounded prime gaps |
| 6 (low / medium / high) | 101–107 / 108–113 / 114–120 | Central problems open for 50–100+ years up to Millennium level | Mordell conjecture; Fermat's Last Theorem; Poincaré conjecture |
