# Reproducing the proofs

From a fresh clone with elan and Python 3.10 or later installed, run

```sh
lake exe cache get
python tools/verify.py
```

Use `python3` on systems where that is the Python 3 executable. Lean is pinned to 4.33.1 and mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. The verifier checks the mathlib checkout, compiles the complete proof directly from source, checks the axiom reports for both final theorems, then runs the finite computations. You can also run the individual checks from the repository root.

| Command | Coverage |
| --- | --- |
| `lake env lean Sun51.lean` | Both universal theorems, including the empty determinant at 3 and composite moduli |
| `python tools/audit_num.py 301` | Direct Jacobi-symbol determinants for every odd integer from 3 through 301, with comparisons outside the hypotheses |
| `python tools/check_blocks.py` | The two factors of the prime determinant for primes congruent to 3 modulo 4 from 7 to 199 |
| `python tools/check_lean_route.py` | Exact matrix identities used in the formal proof, on fixed random samples and prime examples |

To rebuild the paper, run `pdflatex sun-5-1.tex` twice in `paper/`. The SHA-256 manifest in the repository root covers the manuscript source, PDF, and the audited Lean file.
