#!/usr/bin/env python3
"""Compute the certificates in numerics/certificates/ (only needed to regenerate them; ~3 min).

beta_{1/2,1}: n=512; beta_{1/2,2}: n=64. (beta_{3/2,3} uses the vector Zs stored in KQ6_7c.)
Each is a linear program over frequencies, solved by exchange: solve on a finite set of
frequencies, evaluate on a fine grid, add the local maxima (refined by Newton), repeat.
"""
import json, os, sys
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))

def col(kappa, x, lam):
    u = np.outer(x, lam)
    return (np.sin(u) if kappa == 1 else np.cos(u) - 1) * lam ** -0.5

def refine(kappa, x, z, lam, step):
    """Move each frequency to the nearby maximum of |z.A(lam)| (parabolic steps)."""
    top = np.pi / x[0]
    for d in (step / 2, step / 20, step / 200):
        f = [np.abs(z @ col(kappa, x, np.clip(lam + e, 1e-6, top))) for e in (-d, 0, d)]
        den = f[0] - 2 * f[1] + f[2]
        mv = np.where(den < 0, d * (f[0] - f[2]) / (2 * np.where(den == 0, 1, den)), 0)
        lam = np.clip(lam + np.clip(mv, -step, step), 1e-6, top)
    return lam

def solve(kappa, n):
    x = np.arange(1, n + 1) / (2 * n)
    b = x if kappa == 1 else x ** 2 / 2
    top, step = 2 * np.pi * n, 0.02
    fine = np.append(np.arange(step, top, step), top)
    act = np.unique(np.concatenate([np.geomspace(1e-2, 1, 20), np.linspace(1, top, 3 * n)]))
    for it in range(30):
        A = col(kappa, x, act)
        r = linprog(-b, A_ub=np.vstack([A.T, -A.T]), b_ub=np.ones(2 * len(act)),
                    bounds=(None, None), method="highs",
                    options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
        z = r.x
        g = np.concatenate([np.abs(z @ col(kappa, x, c)) for c in np.array_split(fine, len(fine) // 4000 + 1)])
        i = np.where((g[1:-1] >= g[:-2]) & (g[1:-1] >= g[2:]) & (g[1:-1] > 1 - 1e-3))[0] + 1
        pk = refine(kappa, x, z, fine[i], step)
        if len(pk) == 0: break
        v = np.abs(z @ col(kappa, x, pk)).max()
        print(f"  kappa={kappa} n={n} it={it}: value={-r.fun:.12f} max|G|-1={v - 1:.2e}", flush=True)
        if v - 1 < 1e-9: break
        act = np.unique(np.concatenate([act[np.abs(z @ A) > 0.9], pk]))
    m = r.ineqlin.marginals
    c = m[len(act):] - m[:len(act)]
    c = -c if c @ (z @ A) < 0 else c
    return x, z, c, act

for kappa, n, name in ((1, 512, "beta_half_one"), (2, 64, "beta_half_two")):
    x, z, c, lam = solve(kappa, n)
    keep = np.abs(c) > 0
    c, lam = c[keep], lam[keep]
    A = col(kappa, x, lam)
    b = x if kappa == 1 else x ** 2 / 2
    for _ in range(3):  # remove the LP residual
        c = c + np.linalg.lstsq(A, b - A @ c, rcond=None)[0]
    print(name, "dual", z @ b, "|z|_1", np.abs(z).sum(), "primal", np.abs(c).sum(),
          "residual", np.abs(A @ c - b).max(), "terms", len(c))
    json.dump(dict(n=n, z=[float(v).hex() for v in z], c=[float(v).hex() for v in c],
                   l=[float(v).hex() for v in lam]),
              open(os.path.join(HERE, "certificates", name + ".json"), "w"))
