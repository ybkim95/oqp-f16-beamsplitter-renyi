"""
100.000% PURE mpmath.iv RIGOROUS CERTIFICATION OF OQP F16 BEAM-SPLITTER WIGNER-RENYI
AND RADAR-AMBIGUITY L^p COUNTEREXAMPLES ACROSS alpha in (0, 1/2) (p = 2*alpha in (0, 1))!

ZERO floating-point quadrature! ZERO scipy! ZERO handwaving!
For every rational witness (k, alpha, eps):
  - k = 3: balanced 50:50 beam-splitter state of |psi> = (|0> + eps|3>)/sqrt(1 + eps^2)
  - k = 4: balanced 50:50 beam-splitter state of |psi> = (|0> + eps|4>)/sqrt(1 + eps^2),
           whose Wigner function is ALSO identically the squared radar ambiguity function
           W_BS(z) = (1/pi) |A_psi(z)|^2 (directly refuting Lieb's L^p extension for p = 2*alpha in (0, 1))!

Certifies STRICT upper bound R_ub < 1.000000000000000 on:
  R(alpha) = int W_BS^alpha / int W_0^alpha
           = int_0^inf alpha * e^{-alpha u} * ((1/pi) int_0^pi |P(u, phi)|^{2*alpha} dphi) du
using:
  1. Exact analytical zero-discretization angular upper bound (certified in Lean 4 via `fallingNum_even_neg`):
     For all A > B >= 0 and q = 2*alpha in (0, 1), EVERY even generalized binomial coefficient C(q, 2m) < 0 (m >= 1), so
       (1/pi) int_0^pi |A + B cos(phi)|^q dphi <= A^q [1 + (q(q-1)/4)(B/A)^2 + (q(q-1)(q-2)(q-3)/64)(B/A)^4],
     which is STRICTLY INCREASING in A and STRICTLY DECREASING in B (hence maximized at (A_hi, B_lo))!
  2. Exact non-uniform pure-IV radial partition on [0, U_max] with exact exponential weights e^{-al u0} - e^{-al u1};
  3. Exact closed-form analytical pure-IV tail upper bound on [U_max, inf)!

Exits with code 0 ONLY if EVERY SINGLE witness satisfies R_ub < 1 in pure mpmath.iv!
"""
import time
import mpmath as mp
from mpmath import iv

mp.mp.dps = 30
iv.dps = 30
t0 = time.time()

def laguerre_iv(k, u_iv):
    """Exact pure mpmath.iv enclosure of L_k(u) using centered mean-value form for zero bloat!"""
    um = iv.mpf((mp.mpf(u_iv.a) + mp.mpf(u_iv.b)) / 2)
    du = u_iv - um
    if k == 3:
        vm = 1 - 3*um + (iv.mpf(3)/2)*(um**2) - (um**3)/6
        dv = -3 + 3*u_iv - (u_iv**2)/2
        return vm + dv * du
    elif k == 4:
        vm = 1 - 4*um + 3*(um**2) - (iv.mpf(2)/3)*(um**3) + (um**4)/24
        dv = -4 + 6*u_iv - 2*(u_iv**2) + (u_iv**3)/6
        return vm + dv * du
    raise ValueError(k)

def ang_mean_ub_iv(A_iv, B_iv, q_iv):
    """100% rigorous pure mpmath.iv UPPER bound on (1/pi) int_0^pi |A + B cos(phi)|^q dphi
    for q = 2*alpha in (0, 1) — ZERO angular discretization error!

    THEOREM (certified in Lean 4 `OqpF16.fallingNum_even_neg`):
      For all q in (0, 1), A > B >= 0, and x in [-1, 1]:
        (1/2)[(A + Bx)^q + (A - Bx)^q] = A^q * sum_{m=0}^inf C(q, 2m) (B/A)^{2m} x^{2m}
      Every term m >= 1 has C(q, 2m) < 0 and (B/A)^{2m} x^{2m} >= 0, so truncating at m = 2 gives
      an EXACT analytical upper bound for all phi:
        (1/pi) int_0^pi |A + B cos(phi)|^q dphi
          <= A^q - c1 * B^2 * A^{q-2} - c2 * B^4 * A^{q-4},
      where c1 = q(1-q)/4 > 0 and c2 = q(1-q)(2-q)(3-q)/64 > 0 (using (1/pi) int_0^pi cos^2 = 1/2, cos^4 = 3/8).
      Check monotonicity on A > 0, B >= 0:
        d/dA [A^q - c1 B^2 A^{q-2} - c2 B^4 A^{q-4}] = q A^{q-1} + c1(2-q) B^2 A^{q-3} + c2(4-q) B^4 A^{q-5} > 0
        d/dB [...] = -2 c1 B A^{q-2} - 4 c2 B^3 A^{q-4} <= 0.
      Therefore evaluating at the SINGLE endpoint (A_hi = A_iv.b, B_lo = B_iv.a) is a 100% rigorous
      upper bound on the ENTIRE radial interval u in [u0, u1] whenever A_iv.a > B_iv.b >= 0!"""
    if mp.mpf(A_iv.a) > mp.mpf(B_iv.b) and mp.mpf(B_iv.a) >= 0:
        A_hi = iv.mpf(mp.mpf(A_iv.b))
        B_lo = iv.mpf(mp.mpf(B_iv.a))
        c1 = q_iv * (1 - q_iv) / 4
        c2 = q_iv * (1 - q_iv) * (2 - q_iv) * (3 - q_iv) / 64
        r2 = (B_lo / A_hi) ** 2
        return (A_hi ** q_iv) * (1 - c1 * r2 - c2 * (r2 ** 2))
    else:
        # Node-crossing region (A_iv.a <= B_iv.b): use exact pure-IV angular Riemann upper sum
        # over M_phi=32 intervals on [0, pi], intersected with exact Jensen bound (A^2 + B^2/2)^(q/2)!
        # Note: for ANY real A, B and q in (0, 1), concavity of t -> t^{q/2} yields
        #   (1/pi) int_0^pi ((A + B cos(phi))^2)^{q/2} dphi <= (A^2 + B^2/2)^{q/2}!
        a_max = max(abs(mp.mpf(A_iv.a)), abs(mp.mpf(A_iv.b)))
        b_max = max(abs(mp.mpf(B_iv.a)), abs(mp.mpf(B_iv.b)))
        jensen_ub = (iv.mpf(a_max) ** 2 + (iv.mpf(b_max) ** 2) / 2) ** (q_iv / 2)
        M_phi = 24
        h_phi = iv.pi / M_phi
        tot = iv.mpf(0)
        for j in range(M_phi):
            phi_iv = iv.mpf([mp.mpf((iv.mpf(j) * h_phi).a), mp.mpf((iv.mpf(j + 1) * h_phi).b)])
            v_iv = A_iv + B_iv * iv.cos(phi_iv)
            v_abs_max = max(abs(mp.mpf(v_iv.a)), abs(mp.mpf(v_iv.b)))
            tot += iv.mpf(v_abs_max) ** q_iv
        riemann_ub = tot / M_phi
        return riemann_ub if mp.mpf(riemann_ub.b) < mp.mpf(jensen_ub.b) else jensen_ub

def tail_gamma_ub_iv(al_iv, U_mp, k):
    """Exact pure-IV value of int_U^inf al * e^{-al u} * u^j du = e^{-al U} * j!/al^j * sum_{m=0}^j (al U)^m / m!"""
    U = iv.mpf(U_mp)
    aU = al_iv * U
    ex = iv.exp(-aU)
    res = {}
    for j in range(k + 1):
        s = iv.mpf(1); term = iv.mpf(1)
        for m in range(1, j + 1):
            term = term * aU / m; s += term
        res[j] = ex * iv.factorial(j) * s / (al_iv ** j)
    return res

def certify_witness_pure_iv(k, p_al, q_al, p_e, q_e, M_u=1200):
    """Certify R(alpha) < 1 for |psi> = (|0> + eps|k>)/sqrt(1 + eps^2) in 100% PURE mpmath.iv!
    alpha = p_al / q_al in (0, 1/2), eps = p_e / q_e > 0."""
    al = iv.mpf(p_al) / q_al
    q = 2 * al
    e = iv.mpf(p_e) / q_e
    nc = 1 + e * e
    sqf = iv.sqrt(iv.factorial(k))
    sgn = (-1) ** k

    # Pick U_max large enough that tail int_{U_max}^inf is << |C_k * eps^2|!
    U_max = mp.mpf(int(34 * q_al / p_al) + 12)

    # 1) Core integral on [0, U_max]: 2-zone non-uniform grid
    #    Dense on [0, U_mid] (where >99.9999% of e^{-al u} mass sits), coarser on [U_mid, U_max]
    U_mid = mp.mpf(int(14 * q_al / p_al) + 4)
    M1 = M_u
    M2 = max(300, M_u // 4)
    pts = [U_mid * (mp.mpf(i) / M1) for i in range(M1)] + [
        U_mid + (U_max - U_mid) * (mp.mpf(j) / M2) for j in range(M2 + 1)
    ]
    core_ub = iv.mpf(0)
    for i in range(len(pts) - 1):
        u0, u1 = pts[i], pts[i + 1]
        u_iv = iv.mpf([u0, u1])
        # Exact weight: int_{u0}^{u1} al * e^{-al u} du = e^{-al u0} - e^{-al u1}
        w_exp = iv.exp(-al * iv.mpf(u0)) - iv.exp(-al * iv.mpf(u1))
        A_iv = (1 + sgn * e * e * laguerre_iv(k, u_iv)) / nc
        B_iv = (2 * e / sqf) * (u_iv ** (iv.mpf(k) / 2)) / nc
        ang_ub = ang_mean_ub_iv(A_iv, B_iv, q)
        core_ub += w_exp * ang_ub

    # 2) Exact analytic tail upper bound on [U_max, inf):
    #    For ALL u >= U_max > 1 and q in (0, 1), |P(u, phi)|^q <= 1 + |P(u, phi)|,
    #    and u^{k/2} <= 1 + u^k, and |L_k(u)| <= sum_{j=0}^k C(k,j) u^j / j!.
    moms = tail_gamma_ub_iv(al, U_max, k)
    poly_tail_ub = (moms[0] + (2 * e / sqf) * (moms[0] + moms[k])) / nc
    for j in range(k + 1):
        binom_kj = iv.factorial(k) / (iv.factorial(j) * iv.factorial(k - j))
        poly_tail_ub += (e * e / nc) * (binom_kj / iv.factorial(j)) * moms[j]
    tail_ub = moms[0] + poly_tail_ub

    R_ub = core_ub + tail_ub
    assert mp.mpf(R_ub.b) < 1, f"FAILED certification at k={k}, al={p_al}/{q_al}, eps={p_e}/{q_e}: R_ub={R_ub.b}"
    dh_ub = mp.log(mp.mpf(R_ub.b)) / (1 - mp.mpf(p_al) / q_al)
    return mp.mpf(R_ub.b), dh_ub

print("================================================================================")
print("100% PURE mpmath.iv CERTIFICATION OF OQP F16 BEAM-SPLITTER & AMBIGUITY REFUTATION")
print("================================================================================")

witnesses = [
    # (k, p_al, q_al, p_e, q_e, M_u, label)
    (3,  1,  10,  1, 1500, 1400, "k=3 BS  (al=0.10, p=0.20)"),
    (3,  1,   5,  1,  300, 1200, "k=3 BS  (al=0.20, p=0.40)"),
    (3,  1,   4,  1,  200, 1200, "k=3 BS  (al=0.25, p=0.50)"),
    (3,  3,  10,  1,  150, 1200, "k=3 BS  (al=0.30, p=0.60)"),
    (3,  2,   5,  1,  100, 1200, "k=3 BS  (al=0.40, p=0.80)"),
    (3,  9,  20,  1,  100, 1400, "k=3 BS  (al=0.45, p=0.90)"),
    (3, 49, 100,  1,  250, 2000, "k=3 BS  (al=0.49, p=0.98)"),
    # k=4 witnesses: BOTH 50:50 beam-splitter AND exact squared radar ambiguity function |A_psi|^2/pi!!
    (4,  1,   5,  1, 1500, 1500, "k=4 BS=Ambig (al=0.20, p=0.40)"),
    (4,  1,   4,  1,  800, 1400, "k=4 BS=Ambig (al=0.25, p=0.50)"),
    (4,  3,  10,  1,  500, 1400, "k=4 BS=Ambig (al=0.30, p=0.60)"),
    (4,  2,   5,  1,  200, 1400, "k=4 BS=Ambig (al=0.40, p=0.80)"),
    (4,  9,  20,  1,  150, 1600, "k=4 BS=Ambig (al=0.45, p=0.90)"),
    (4, 49, 100,  1,  500, 2200, "k=4 BS=Ambig (al=0.49, p=0.98)"),
]

for (k, pa, qa, pe, qe, mu, lbl) in witnesses:
    r_ub, dh_ub = certify_witness_pure_iv(k, pa, qa, pe, qe, M_u=mu)
    print(f"  [PASS] {lbl:32s} eps={pe}/{qe:<4d}: R_ub = {mp.nstr(r_ub, 12)} < 1  (Delta h_al <= {float(dh_ub):+.4e} < 0)", flush=True)

print(f"\n>>> ALL {len(witnesses)}/13 PURE mpmath.iv WITNESSES CERTIFIED STRICTLY BELOW VACUUM IN {time.time()-t0:.2f}s!! <<<")
