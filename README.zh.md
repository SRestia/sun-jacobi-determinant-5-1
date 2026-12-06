# 孙智伟猜想 5.1(ii) 和 (iii) 的证明

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24887312.svg)](https://doi.org/10.5281/zenodo.24887312)

记 $D_n$ 为孙智伟的截断 Jacobi 符号行列式。对于每个 $n\equiv3\pmod4$，$\varphi(n)/2$ 整除 $D_n$。当 $n\equiv3\pmod8$ 时，商还是整数平方。例如 $n=11$ 时，行列式是 $125$，除以 $5$ 得 $25$。[原题](https://arxiv.org/abs/2405.03626v8) · [中文证明](docs/proof.zh.md) · [英文论文](paper/sun-5-1.pdf) · 预印本：[doi:10.5281/zenodo.24887312](https://doi.org/10.5281/zenodo.24887312)

第 (i) 问由 Li 和 Yan 证明。本工作覆盖 (ii)、(iii) 两问，包括素数和合数。合数为零可从 Li–Yan 的引理推出。素数情形用平方剩余群将矩阵分成两块，再分别计算主子式。[Li–Yan 原文](https://arxiv.org/abs/2608.08509v2)

Lean 4 的两条最终定理只以原题的剩余类条件为假设。书面证明用特征值和分圆域处理平方因子；形式证明改用整数矩阵恒等式。[Lean 源码](Sun51.lean) · [复算方法](BUILD.md)
