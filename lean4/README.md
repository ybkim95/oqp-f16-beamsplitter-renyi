# Pure-Kernel Lean 4 Formalization for OQP F16

Self-contained **Lean 4.20.0** kernel formalization (zero external dependencies — pure `Init` only, zero `sorry`, zero `native_decide`, zero custom axioms) proving the exact algebraic & sign-structure core of our resolution of the Beam-Splitter Wigner–Rényi conjecture for all $\alpha \in (0, 1/2)$ and Lieb's radar-ambiguity $L^p$ extension for all $p \in (0, 1)$.

## Verify in 3 Seconds

```bash
lean OqpF16.lean
```

Expected output: exit code `0`, zero warnings, and `#print axioms` listing **strictly** `[propext, Quot.sound]` (not even `Classical.choice`!) on every single exported theorem:

| Theorem | Exact Statement | Axioms |
| :--- | :--- | :--- |
| `OqpF16.F_two_zero` | `F_homog 2 p q = 0` ($k = 2$ Gaussian squeezing invariance) | `[propext, Quot.sound]` |
| `OqpF16.F_half_zero` | `F_homog k 1 2 = 0` (exact critical order $\alpha_c = 1/2$) | `[propext, Quot.sound]` |
| `OqpF16.F_three_factored` | `F_homog 3 p q = -p * (q - p) * (q - 2 * p)` | `[propext, Quot.sound]` |
| `OqpF16.F_four_factored` | `F_homog 4 p q = -2 * p * q * (q - p) * (q - 2 * p)` | `[propext, Quot.sound]` |
| `OqpF16.F_homog_step` | Universal recurrence for all $k \ge 2$ | `[propext, Quot.sound]` |
| `OqpF16.F_neg_all_k_ge_3` | $\forall k \ge 3,\; 0 < p,\; 2p < q \implies F_{\text{homog}}(k, p, q) < 0$ | `[propext, Quot.sound]` |
| `OqpF16.F_pos_all_k_ge_3_above_half` | $\forall k \ge 3,\; 0 < p < q < 2p \implies F_{\text{homog}}(k, p, q) > 0$ | `[propext, Quot.sound]` |
| `OqpF16.binomial_theorem_all_k` | Exact binomial theorem $\sum_{j=0}^k \binom{k}{j} a^{k-j} b^j = (a+b)^k$ | `[propext, Quot.sound]` |
| `OqpF16.laguerre_laplace_identity_all_k` | Algebraic core of $\alpha \int_0^\infty L_k(u) e^{-\alpha u}\,du = (1 - 1/\alpha)^k$ | `[propext, Quot.sound]` |
| `OqpF16.fallingNum_even_neg` | $\forall m \ge 1,\; 0 < p < d \implies \binom{p/d}{2m} < 0$ (certifies pure-IV angular upper bound) | `[propext, Quot.sound]` |
