"""Analytic derivatives for the offline current-line figure.

Both the image representation and the separated expansion are differentiated
directly. Arrays contain only strictly interior points. The endpoint angles
are limits from the proof. The display never evaluates curvature at a pole.
"""
import json
from math import inf, isfinite

import numpy as np
from scipy import special as sp

from curves import HERE, SHIFTS, WEIGHTS, require


def field(a, c, r, z, spectral=False, modes=96):
    """Return v_r, v_z, v_rr, v_rz, v_zz in the normalized meridian."""
    x, y = r[..., None], z[..., None]
    out = np.zeros((5,) + r.shape)
    if not spectral:
        for sign in (1, -1):
            d = y - SHIFTS - sign*a
            rho2 = x*x + d*d
            g = (sign*WEIGHTS) / (rho2*np.sqrt(rho2))
            out[0] -= np.sum(g*x*d, axis=-1)
            out[1] += np.sum(g*x**2, axis=-1)
            out[2] += np.sum(g*d*(3*x*x/rho2 - 1), axis=-1)
            out[3] += np.sum(g*x*(3*d*d/rho2 - 1), axis=-1)
            out[4] -= np.sum(g*3*x*x*d/rho2, axis=-1)
    if spectral or isfinite(c):
        lam = (np.arange(modes) + .5)*np.pi
        t = x*lam
        b1 = -sp.k1(t) if spectral else 0.
        b0 = sp.k0(t) if spectral else 0.
        if isfinite(c):
            edge = c*lam
            tail = np.exp(t-2*edge)*(sp.k1e(edge)/sp.i1e(edge))
            b1 = b1 + sp.i1e(t)*tail
            b0 = b0 + sp.i0e(t)*tail
        cm = 4*np.sin(lam*a)*np.cos(lam*y)
        sm = 4*np.sin(lam*a)*np.sin(lam*y)
        out[0] += np.sum(t*b0*cm, axis=-1)
        out[1] -= np.sum(t*b1*sm, axis=-1)
        out[2] += np.sum(lam*(b0 + t*b1)*cm, axis=-1)
        out[3] -= np.sum(lam*t*b0*sm, axis=-1)
        out[4] -= np.sum(lam*t*b1*cm, axis=-1)
    return out


def quantities(derivatives):
    vr, vz, vrr, vrz, vzz = derivatives
    k = vrr*vz*vz - 2*vrz*vz*vr + vzz*vr*vr
    return np.degrees(np.arctan2(-vr, vz)), k / np.hypot(vr, vz)**3


def prepare():
    raw = json.loads((HERE/'explorer.json').read_text())
    s = np.array(raw['levels'])
    steps = raw['steps']
    grid = np.sin(np.arange(1,steps) * (.5*np.pi/steps))
    worst = np.zeros(4)
    count = 0
    panels = []
    for panel in raw['panels']:
        a, c = panel['height'], panel['wall'] or inf
        r = np.array(panel['exits'])[:,None]*grid
        z = np.array(panel['z'])[:,1:-1]
        v = field(a,c,r,z)
        angle, curvature = quantities(v)
        require(np.all(v[1] > 0) and np.all(curvature > 0), "interior signs")
        # Cover the part where the vertical series converges rapidly.
        mask = r > .143
        reference = field(a,c,r[mask],z[mask],spectral=True,modes=136)
        ra, rk = quantities(reference)
        residual = np.abs(v[2]-v[0]/r+v[4])/(1+np.abs(v[2])+np.abs(v[4]))
        errors = [np.max(residual),
                  np.max(np.abs(reference-v[:,mask])/(1+np.abs(reference))),
                  np.max(np.abs(ra-angle[mask])),
                  np.max(np.abs(rk-curvature[mask])/(1+rk))]
        worst = np.maximum(worst,errors)
        count += int(np.sum(mask))
        start = np.degrees(np.arcsin(s / (2 if a == 1 else 1) - 1))
        headings = np.c_[start,angle,np.full(len(s),-90.)]
        require(np.min(-np.diff(headings, axis=-1)) > 0, "tangent turns")
        require(np.min(-np.diff(headings.round(7), axis=-1)) > 0, "angle precision")
        panels.append(dict(angle=headings.round(7).tolist(),k=curvature.round(9).tolist()))
    require(np.all(worst < np.array([1.e-9,1.e-9,2.e-8,1.e-8])), f"cross-check {worst}")
    (HERE/'tangents.json').write_text(json.dumps(panels,separators=(',',':'))+'\n')
    print('Interior samples', (steps-1)*len(panels)*len(s))
    print('Samples checked with both expansions',count)
    for label, val in zip(['PDE scaled residual','derivative scaled discrepancy',
                           'direction degrees absolute discrepancy','curvature scaled discrepancy'],worst):
        print(f'{label} {val:.4g}')
    print('PASS. All displayed tangent angles decrease. Positive curvature at all sampled points.')


if __name__ == '__main__':
    prepare()
