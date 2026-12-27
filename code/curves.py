"""Figure data for Nobili's experiment. All lengths use unit layer depth.

Use Python 3, NumPy and SciPy. These calculations only illustrate the theorem.
The two expansions are independent in the absence of a wall. See README.md.
"""
from __future__ import annotations

import json
from math import comb, inf, isfinite
from pathlib import Path

import numpy as np
from scipy import special as sp
from scipy.optimize import brentq

HERE = Path(__file__).resolve().parent
LEVELS = np.array([.12, .30, .54, .78, 1., 1.24, 1.48, 1.69, 1.84, 1.94])


def images(m=40):
    # Keep |j|<3 exactly. Euler sum each of the two alternating tails.
    weights = np.array([comb(m, j) / 2**m for j in range(m+1)])
    w = np.r_[np.ones(3), np.cumsum(weights[:0:-1])[::-1]]
    j = np.arange(1 - len(w), len(w))
    return 2*j, (1 - 2*(j % 2))*w[abs(j)]


SHIFTS, WEIGHTS = images()


def stream(a, c, r, z, modes=40, spectral=False):
    """Evaluate the stream using images or a separated vertical series."""
    r, z = np.broadcast_arrays(r, z)
    x, y = r[..., None], z[..., None]
    if spectral:
        total = 2.
    else:
        lower, upper = y - SHIFTS - a, y - SHIFTS + a
        total = 2. + np.sum(WEIGHTS*(lower / np.hypot(x, lower) - upper / np.hypot(x, upper)), axis=-1)
    if isfinite(c) or spectral:
        lam = (np.arange(modes) + .5)*np.pi
        t = x*lam
        kernel = -sp.k1(t) if spectral else 0.
        if isfinite(c):
            edge = c*lam
            kernel += sp.i1e(t)*np.exp(t-2*edge)*(sp.k1e(edge)/sp.i1e(edge))
        total = total + 4*r*np.sum(np.sin(lam*a)*kernel*np.cos(lam*y), axis=-1)
    return total


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def curves(a, c, count=144):
    hi = c if isfinite(c) else 12.
    tips = np.array([brentq(lambda r: stream(a, c, r, 0.)-s, 0., hi,
                           xtol=2.e-14, maxiter=72) for s in LEVELS])
    require(np.all(np.diff(tips)>0), "exit order")
    theta = np.arange(1,count)*(.5*np.pi/count)
    radii = tips[:,None]*np.sin(theta)
    lo, hi = np.zeros_like(radii), np.ones_like(radii)
    for _ in range(48):
        z = (lo + hi)/2.
        low = stream(a,c,radii,z) < LEVELS[:,None]
        lo, hi = np.where(low,z,lo), np.where(low,hi,z)
    heights = (lo+hi)/2.
    err = np.max(np.abs(stream(a,c,radii,heights)-LEVELS[:,None]))
    require(err < 2.e-10, ("bisection",a,c,err))
    # A separate spectral calculation wherever its tail is uniformly small.
    mask = radii > .15
    check = stream(a,c,radii[mask],heights[mask],modes=128,spectral=True)
    other = np.max(np.abs(check-np.broadcast_to(LEVELS[:,None],radii.shape)[mask]))
    require(other < 4.e-10, ("vertical modes",a,c,other))
    y = np.c_[np.full(len(tips),a),heights,np.zeros(len(tips))]
    r = np.c_[np.zeros(len(tips)),radii,tips]
    turns = -np.diff(np.diff(y)/np.diff(r))
    require(np.min(turns)>0., ("chord slope test",a,c,np.min(turns)))
    extra = stream(a,c,tips,0.,modes=80)
    require(np.max(np.abs(extra-LEVELS))<2.e-11, "plate")
    return dict(height=a,wall=c if isfinite(c) else None,exits=tips.round(11).tolist(),
                z=y.round(11).tolist()), err, other


def compile_data(extended=False):
    configs=[(.5,1.8),(1.,inf)]
    if extended:
        configs += [(a,c) for c in (1.,1.8,inf) for a in (.25,.5,.75,1.)
                    if (a,c) not in configs]
    out=dict(steps=144,levels=LEVELS.tolist(),panels=[])
    for a,c in configs:
        data, err, other=curves(a,c,out["steps"])
        out["panels"].append(data)
        print(f"Depth {a:.2f}   radius {c:3}   image residual {err:.1e}   spectral residual {other:.1e}")
    name = "explorer.json" if extended else "panels.json"
    (HERE/name).write_text(json.dumps(out,separators=(",",":"))+"\n",encoding="ascii")
    print(f"PASS. {len(configs)*len(LEVELS)} illustrated current lines. All sampled chord slopes decrease.")


if __name__ == "__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true")
    compile_data(parser.parse_args().extended)
