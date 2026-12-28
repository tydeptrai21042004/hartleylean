#!/usr/bin/env python3
"""Check the numerical hypotheses of the theorems in KQ6_7e_BoSung_beta.lean (~20 s).

  AS.beta_half_one                  0.917777 < beta_{1/2,1} < 0.918230
  AS.beta_half_two_lower            0.214848 < beta_{1/2,2}
  AS.beta_three_halves_three_lower  0.215069 < beta_{3/2,3}

Finite sums and residuals use ball arithmetic (Arb, through python-flint). Suprema over
frequency grids use a double-precision FFT plus an explicit safety margin, so this is a
careful numerical check, not a formal proof: Lean takes these inequalities as hypotheses.
"""
import json, os, re, sys
import numpy as np
from flint import arb, ctx, fmpq

ctx.prec = 128
HERE = os.path.dirname(os.path.abspath(__file__))
ok = True

def check(label, value, cond):
    global ok
    ok &= bool(cond)
    print(f"  [{'ok' if cond else 'FAIL'}] {label}: {value}")

def load(name):
    d = json.load(open(os.path.join(HERE, "certificates", name + ".json")))
    return d["n"], *[[float.fromhex(v) for v in d[k]] for k in "zcl"]

def A(x): return arb(x)          # exact: a float is a dyadic rational
def up(x): return float(x.upper()) * (1 + 1e-15)

def trig_grid(z, N):
    """(sum z_j e^{2 pi i j m/N})_m for m=0..N/2, and an a-priori bound for the FFT error."""
    a = np.zeros(N); a[1:len(z) + 1] = z
    F = np.fft.rfft(a)
    err = 8 * np.log2(N) * 2.3e-16 * np.sqrt(N) * np.linalg.norm(z)
    return F, err

# ------------------------------------------------------------------ beta_{1/2,1}
print("beta_{1/2,1}  (theorem AS.beta_half_one)")
n, z, c, l = load("beta_half_one")
top = 2 * arb.pi() * n
num = sum((A(v) * fmpq(j + 1, 2 * n) for j, v in enumerate(z)), arb(0))
z1 = sum((abs(A(v)) for v in z), arb(0))
cost = sum((abs(A(v)) for v in c), arb(0))
check("sum z_j x_j >= 0.91777986", num.str(12), num > arb("0.91777986"))
check("|z|_1 <= 67.60891", z1.str(12), z1 < arb("67.60891"))
check("|c|_1 <= 0.917781086166278", cost.str(14), cost < arb("0.917781086166278"))
check("all frequencies in [0, pi/h]", len(l), all(0 <= v and A(v) <= top for v in l))
s = [A(v).sqrt() for v in l]
res = 0.0
for j in range(1, n + 1):
    x = fmpq(j, 2 * n)
    r = arb(x) - sum((A(ci) * (A(li) * x).sin() / si for ci, li, si in zip(c, l, s)), arb(0))
    res = max(res, up(abs(r)))
check("residual <= 2.0880e-12", f"{res:.3e}", res < 2.0880e-12)
# Grid D = {m pi/5130}, 0 <= m <= 5130*1024; lambda_m x_j = 2 pi j m/(2*5130*1024).
N = 2 * 5130 * 2 * n
F, err = trig_grid(z, N)
m = np.arange(1, 5130 * 2 * n + 1)
w = (m * np.pi / 5130) ** -0.5
P = float(np.max((np.abs(F.imag[1:len(m) + 1]) + err) * w))
check("max over grid |z.A| <= 1.0000013909", f"{P:.12f} (margin {err * w[0]:.1e})", P < 1.0000013909)

# ------------------------------------------------------------- lower bounds, kappa = 2, 3
def dual_sup(z, n, s, kappa, M):
    """Bound sup_{l>0} |f(l)|, f(l) = sum z_j K_l(x_j) = l^{-s} g(l), x_j = j/(2n).

    g(l) = sum z_j (cos l x_j - 1) (kappa=2) or sum z_j sin l x_j (kappa=3, using sum j z_j = 0).
    |g| is symmetric and 4 pi n-periodic and l^{-s} decreases, so l in (0, 2 pi n] suffices.
    For l <= 1/4: Taylor at 0. Otherwise, with grid step d and e = d/2:
    |f(l+t)| <= |f| + e|f'| + e^2/2 |f''| + e^3/6 sup|f'''|, |t| <= e.
    """
    x = np.arange(1, n + 1) / (2 * n); z = np.array(z); az = np.abs(z)
    d = 4 * np.pi * n / M; e = d / 2; l0 = 0.25
    l = np.arange(1, M // 2 + 1) * d
    F0, e0 = trig_grid(z, M); F1, e1 = trig_grid(z * x, M); F2, e2 = trig_grid(z * x * x, M)
    # numpy uses e^{-i...}: Re F = sum z cos, Im F = -sum z sin.
    if kappa == 2:
        g0, g1, g2 = F0.real[1:] - z.sum(), F1.imag[1:], -F2.real[1:]
        e0 *= 2
    else:
        g0, g1, g2 = -F0.imag[1:], F1.real[1:], F2.imag[1:]
    f0 = np.abs(g0) + e0
    f1 = np.abs(g1 - s * g0 / l) + e1 + s * e0 / l
    f2 = (np.abs(g2 - 2 * s * g1 / l + s * (s + 1) * g0 / l ** 2)
          + e2 + 2 * s * e1 / l + s * (s + 1) * e0 / l ** 2)
    S = lambda p: np.sum(az * x ** p)
    k = l >= l0 - d
    l, f0, f1, f2 = l[k], f0[k], f1[k], f2[k]
    r = l - d
    f3 = (S(3) + 3 * s * S(2) / r + 3 * s * (s + 1) * S(1) / r ** 2
          + 2 * s * (s + 1) * (s + 2) * S(0) / r ** 3)
    big = np.max(l ** -s * (f0 + e * f1 + e * e / 2 * f2) + r ** -s * e ** 3 / 6 * f3)
    c = 2 if kappa == 2 else 6
    small = (l0 ** (kappa - s) * (abs(np.sum(z * x ** kappa)) + 1e-9) / c
             + l0 ** (kappa + 2 - s) * S(kappa + 2) / (c * (kappa + 1) * (kappa + 2)))
    return max(small, big) * (1 + 1e-12)

print("beta_{1/2,2}  (theorem AS.beta_half_two_lower)")
n, z, _, _ = load("beta_half_two")
num = sum((A(v) * fmpq((j + 1) ** 2, 8 * n * n) for j, v in enumerate(z)), arb(0))
Q = dual_sup(z, n, 0.5, 2, 2 ** 22)
check("0.214848 * Q < sum z_j x_j^2/2", f"{num.str(12)}, Q = {Q:.10f}", num > arb("0.214848") * A(Q))

print("beta_{3/2,3}  (theorem AS.beta_three_halves_three_lower)")
src = open(os.path.join(HERE, "..", "KQ6_7c_BoSung_enclosures.lean"), encoding="utf8").read()
Z = [int(v) for v in re.search(r"def Zs : List Int := \[(.*?)\]", src, re.S).group(1).split(",")]
n = len(Z)
check("n = 256 and sum j z_j = 0 exactly", n, n == 256 and sum((j + 1) * v for j, v in enumerate(Z)) == 0)
num = arb(fmpq(sum((j + 1) ** 3 * v for j, v in enumerate(Z)), 6 * (2 * n) ** 3 * 2 ** 34))
Q = dual_sup([v / 2 ** 34 for v in Z], n, 1.5, 3, 2 ** 24)
check("0.215069 * Q < sum z_j x_j^3/6", f"{num.str(12)}, Q = {Q:.10f}", num > arb("0.215069") * A(Q))

print("ALL NUMERICAL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
