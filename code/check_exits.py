"""Numerical checks for the distant-exit proposition.

Work with the top gap y = 1-z and ratios to the radial free first mode.
Evaluate a small wall subtraction also by direct high precision arithmetic.
All comparisons here are finite controls on the separate analytic proof.
"""
from functools import lru_cache
import math
import numpy as np
import mpmath as mp
from scipy.optimize import brentq
from scipy.special import i0e, i1e, k0e, k1e, roots_legendre

K = np.pi/2
P = np.arange(1, 24, 2, dtype=float)
NU = K*P
SIGN = (-1.)**np.arange(len(P))
NODES, WEIGHTS = roots_legendre(32)
INF = float('inf')


def need(ok, case):
    if not ok:
        raise ValueError(case)


def wall(x):
    return -math.expm1(-2*K*x)


@lru_cache(maxsize=4096)
def radial(r, gap):
    """Return L, L', L'' at all modes, each divided by r K_1(k r)."""
    x = NU*r
    free = np.exp(-(NU-K)*r)*k1e(x)/k1e(x[0])
    h = NU*gap
    if gap == INF:
        mirror = np.zeros_like(P)
    else:
        mirror = np.exp(-2*h)*(k1e(x+h)/i1e(x+h))*(i1e(x)/k1e(x))
    net = 1-mirror
    # The integral avoids cancellation even when r+gap rounds to r.
    near = h < .5
    if np.any(near):
        dx = h[near, None]*(1+NODES)/2
        w = x[near, None]+dx
        val = (np.exp(-2*dx)/(w*i1e(w)**2)) @ WEIGHTS
        net[near] = (i1e(x[near])/k1e(x[near]))*(h[near]/2)*val
    first = -NU*free*(k0e(x)/k1e(x)+mirror*i0e(x)/i1e(x))
    base = free*net
    second = NU**2*base+first/r
    return base, first, second


def level(a, r, t, d):
    """Compute the height, slope and curvature from the series, not its limit."""
    R = r+t
    need(0 < a <= 1 and r > 0 and t > 0 and d > 0, (a,r,t,d))
    f, fp, fpp = radial(r, d+t)
    coeff = np.sin(NU*a)/math.sin(K*a)
    qr = (R/r)*math.exp(-K*t)*k1e(K*R)/k1e(K*r)
    rhs = qr*(coeff @ radial(R,d)[0])
    weight = coeff*SIGN
    need(rhs > 0, (a,r,t,d,rhs))
    # Use an independent scale for solving. The comparison formula below
    # is not used to find the root.
    scale = min(1., rhs/(K*f[0]))
    def residual(b):
        return (weight*np.sin(NU*(scale*b))) @ f / rhs - 1
    upper = min(1/scale, 2.)
    need(residual(upper) > 0, ('bracket',a,r,t,d))
    b = brentq(residual, 0., upper, maxiter=80, xtol=1.e-14)
    need(abs(residual(b)) < 3.e-13, ('residual',a,r,t,d))
    y = scale*b
    S = weight*np.sin(NU*y)
    C = weight*NU*np.cos(NU*y)
    dy, dr = C @ f, S @ fp
    dyy, dry, drr = -(S*NU**2) @ f, C @ fp, S @ fpp
    slope = dr/dy
    second = (drr-2*dry*slope+dyy*slope*slope)/dy
    kappa = -second/(1+slope*slope)**1.5
    need(0 < y < 1 and dy > 0 and slope < 0 and kappa > 0, (a,r,t,d,slope,second))
    return y, slope, second, kappa


def near_wall():
    # Direct Bessel subtraction with up to 36 missing leading decimals.
    # Large arguments put the functions in the asymptotic evaluation range.
    out = []
    with mp.workdps(90):
        for r in (98, 211):
            for size in ('1.3', '0.05', '1e-8', '1e-19', '1e-36'):
                x, z = (mp.pi/2*r, mp.pi/2*(r+mp.mpf(size)))
                ref = 1 - mp.besselk(1,z)*mp.besseli(1,x)/(mp.besseli(1,z)*mp.besselk(1,x))
                got = radial(r, float(size))[0][0]
                out.append(abs(float(got/ref)-1))
    need(max(out) < 5.e-14, ('wall normalization',out))
    print(len(out), 'direct wall comparisons at 90 digits. Maximum relative error %.3g' % max(out))


def sweep():
    sources = (1., .72, .25, 1.e-24)
    walls = (INF, 4., .35, .0001, 1.e-12, 1.e-36)
    print('r   cases    cosine       middle      exit curvature')
    total = 0
    errors = []
    for r in (6, 12, 24, 48, 96, 192):
        count = 0
        e0 = e1 = e2 = 0.
        for a in sources:
            for t in (.05, .5, 1., 2., .8*r, r, 1.5*r):
                for d in walls:
                    y, slope, second, kappa = level(a,r,t,d)
                    main = math.sqrt((r+t)/r)*math.exp(-K*t)*wall(d)
                    cosine = math.sin(K*y)
                    e0 = max(e0, abs(cosine*wall(t+d)/main-1))
                    if t >= .8*r:
                        vals = [K*y,-slope,-second/K,kappa/K]
                        e1 = max([e1]+[abs(x/main-1) for x in vals])
                    if d == INF and t <= 2:
                        e2 = max(e2, abs(kappa/(K*math.exp(-K*t))-1))
                    count += 1
        total += count
        e = np.array([e0,e1,e2])
        print('%3d %5d    %.5e  %.5e  %.5e' % (r,count,e0,e1,e2))
        need(np.all(e*r < np.array([1.,1.,3.])), (r,e))
        if errors:
            need(np.all(e < errors[-1]), ('refinement', r, e, errors[-1]))
        errors.append(e)
    print('PASS.',total,'series comparisons. Columns report maximum relative errors.')


if __name__ == '__main__':
    near_wall()
    sweep()
