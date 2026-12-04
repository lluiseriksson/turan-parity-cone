# Universal Parity-Barrier Upper Bound for $\pi(H_k^r)$

**Breaking Sidorenko's 44-Year (1982) Barrier Across an Infinite Two-Parameter Cone**

Author: Lluis Eriksson (`Independent Researcher, Östersund, Sweden`, `editor@airr.science`)

## Main Result

For every odd integer $r \ge 3$, every even integer $k$ satisfying $(r+5)/2 \le k \le r + 1$, and every integer $N \ge r + 2$,
$$\frac{\mathrm{ex}(N, H_k^r)}{\binom{N}{r}} \le \frac{N - r}{N - r - 1} \cdot B(r, k), \qquad B(r, k) := \frac{k - 2}{r} - \frac{2k - r - 3}{kr(r + 2)}.$$
In particular, letting $N \to \infty$,
$$\pi(H_k^r) \le \frac{k - 2}{r} - \frac{2k - r - 3}{kr(r + 2)} < \frac{k - 2}{r}$$
throughout the entire strict sub-clique cone $(r+5)/2 \le k \le r - 1$, including:
- **$H_{r-1}^r$ for every odd $r \ge 7$:** $\pi(H_{r-1}^r) \le \frac{r - 3}{r} - \frac{r - 5}{r(r + 2)(r - 1)}$ (e.g., $\pi(H_6^7) \le 107/189 < 4/7$, $\pi(H_8^9) \le 131/198 < 2/3$, $\pi(H_{10}^{11}) \le 47/65 < 8/11$, $\pi(H_{12}^{13}) \le 448/585 < 10/13$). Combined with our companion certified $N=7$ bound $\pi(H_4^5) \le 0.38976884 < 2/5$ (`lluiseriksson/turan-h4-5uniform`), Sidorenko's barrier for $H_{r-1}^r$ is strictly broken for **every odd $r \ge 5$**.
- **$H_{r-3}^r$ for every odd $r \ge 11$:** $\pi(H_{r-3}^r) \le \frac{r - 5}{r} - \frac{r - 9}{r(r + 2)(r - 3)}$ (e.g., $\pi(H_8^{11}) \le 311/572 < 6/11$).
- **Unconditional all-$N$ domination over Markström–Thomassen (2021, Cor. 3.9)** for every $N \ge r + 2$ ($r \ge 5$).

## Independent Verification

1. **Zero-dependency Lean 4.31.0 formalization (`lean/TuranParityCone/`):** 85 theorems (`0 sorry`, `0 admit`, `0 native_decide`, `0` warnings, standard axioms only) covering the complete algebraic core, local `SimpleGraph (r+2)` master inequality, diagonal convexity, algebraic finite-$N$ reduction from stated SOS hypotheses, crossovers, all-$N$ Markström–Thomassen domination, and all 10 Table 1 landmarks:
   ```bash
   cd lean && lake build
   ```
2. **AST-audited pure-integer verifier (`verify/verify_zero_float.py`):**
   ```bash
   python verify/verify_zero_float.py
   ```
3. **Independent exact-`Fraction` cross-auditor (`verify/verify_cross_and_invariance.py`):**
   ```bash
   python verify/verify_cross_and_invariance.py
   ```
