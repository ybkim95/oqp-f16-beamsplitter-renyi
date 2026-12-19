# OQP F16: Exact Refutation of the Beam-Splitter Wigner–Rényi Conjecture for All $\alpha \in (0, 1/2)$ and Lieb's $L^p$ Radar-Ambiguity Extension for All $p \in (0, 1)$

Reproducible verification repository accompanying our submission to **Open Quantum Problems [F16](https://openquantumproblems.org/problems/F16/)** (*Optimal lower bound on the Wigner entropy of Wigner-positive states*).

**Author**: Yubin Kim (MIT Media Lab)  
**Date**: December 19, 2026  

## Headline Results

For every integer $k \ge 3$ and the balanced 50:50 beam-splitter state $\rho_{\varepsilon,k} = \operatorname{Tr}_2[U_{1/2}(|\psi_{\varepsilon,k}\rangle\langle\psi_{\varepsilon,k}|^{\otimes 2})U_{1/2}^\dagger]$ with $|\psi_{\varepsilon,k}\rangle = (|0\rangle + \varepsilon|k\rangle)/\sqrt{1+\varepsilon^2}$:

$$R_\alpha(\rho_{\varepsilon,k}) := \frac{\int_{\mathbb{R}^2} W_{\rho_{\varepsilon,k}}^\alpha\,dx\,dp}{\int_{\mathbb{R}^2} W_0^\alpha\,dx\,dp} = 1 + \frac{2}{\alpha^{k-1}} F_k(\alpha)\,\varepsilon^2 + O_{k,\alpha}(\varepsilon^3), \qquad F_k(\alpha) := (1-\alpha)^k - \alpha^k + 2\alpha - 1.$$

1. **Complete Disproof of Beam-Splitter Wigner–Rényi for ALL $\alpha \in (0, 1/2)$**: $F_k(\alpha) < 0$ strictly for every $k \ge 3$ and every $\alpha \in (0, 1/2)$ (with $F_k(1/2) = 0$ and $F_k(\alpha) > 0$ on $(1/2, 1)$), establishing a **sharp phase transition at $\alpha_c = 1/2$** matching Van Herstraeten & Cerf (2025).
2. **Complete Disproof of Lieb's 1990 Radar-Ambiguity $L^p$ Bound for ALL $p \in (0, 1)$**: For every even $k \ge 4$ (minimally $k = 4$), $W_{\rho_{\varepsilon,k}} = \frac{1}{\pi}|A_{\psi_{\varepsilon,k}}|^2$ is identically the squared radar ambiguity function, proving $\|A_{\psi_{\varepsilon,k}}\|_{L^p} < \|A_{|0\rangle}\|_{L^p}$ for all $p = 2\alpha \in (0, 1)$ (exact sharp threshold $p_c = 1$).
3. **Minimal-Degree $k = 3$ Majorization Failure**: Extends Gröchenig & Nicola (Dec 12, 2026) from $k = 4$ down to the sharp minimal non-Gaussian degree $k = 3$ in five lines via Hardy–Littlewood–Pólya ($F_2(\alpha) \equiv 0$).

> **Honest Scope**: This work resolves the open beam-splitter Wigner–Rényi ($0 < \alpha < 1/2$) and Lieb ambiguity ($0 < p < 1$) subproblems inside OQP F16. The general optimal Shannon constant $c^* = \inf_{\rho \in \mathcal{D}_+} h(W_\rho)$ over all Wigner-positive states remains open.

## Repository Contents & One-Command Verification

| File | Role | Verification Command | Runtime |
| :--- | :--- | :--- | :---: |
| [`OQP_F16_SUBMISSION_MANUSCRIPT.md`](OQP_F16_SUBMISSION_MANUSCRIPT.md) | Complete self-contained analytic proof (zero gaps) | Read directly | — |
| [`lean4/OqpF16.lean`](lean4/OqpF16.lean) | Pure Lean 4.20.0 Core formalization of all 10 algebraic & sign theorems (zero `sorry`, zero `native_decide`, `[propext, Quot.sound]` only) | `lean lean4/OqpF16.lean` | ~3s |
| [`certify_f16_beamsplitter_pure_iv.py`](certify_f16_beamsplitter_pure_iv.py) | 100% pure `mpmath.iv` interval-arithmetic certification of 13 rational witnesses ($k=3$ BS & $k=4$ BS=Ambiguity across $\alpha \in [0.10, 0.49]$) | `python certify_f16_beamsplitter_pure_iv.py` | ~22s |
| [`verify_f16_fock_and_2d.py`](verify_f16_fock_and_2d.py) | Exact Fock-space `Tr_2[U_BS]` check ($\le 1.67\times 10^{-16}$), radar ambiguity identity, 25-digit asymptotic law, & $k=3$ majorization failure | `python verify_f16_fock_and_2d.py` | ~90s |

```bash
pip install -r requirements.txt
lean lean4/OqpF16.lean
python certify_f16_beamsplitter_pure_iv.py
python verify_f16_fock_and_2d.py
```

## License

Code: MIT License. Proof & text: CC BY 4.0. See [`LICENSE`](LICENSE).
