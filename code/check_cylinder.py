"""Finite diagnostics for the cylinder. Requires NumPy and SciPy. No sign inference by sampling."""
import numpy as np
from scipy.special import j0, j1, jn_zeros, i0, i1, k0, k1, roots_legendre

# Explicit bounds on every expansion, image sum, and quadrature.
MODES, RADIAL, IMAGES, NODES = 128, 112, 4096, 112
WALL_ROOTS = jn_zeros(1, RADIAL)
NOD, WEI = roots_legendre(NODES)


def original(r, z, a, B, c, images=IMAGES):
    """3D mixed solution via disk Neumann expansion or alternating Coulomb images."""
    assert z != a
    if np.isinf(c):
        j = np.arange(-images, images+1)
        sign = np.where(j % 2 == 0, 1., -1.)
        charges = np.r_[sign, -sign]
        height = np.r_[2*B*j+a, 2*B*j-a]
        t = z-height
        R = np.hypot(r, t)
        v = 2 + charges @ (t/R)
        ur = charges @ (-r/R**3)
        uz = charges @ (-t/R**3)
        urz = charges @ (3*r*t/R**5)
        uzz = charges @ ((2*t*t-r*r)/R**5)
    else:
        lam = WALL_ROOTS/c
        amp = 4/(c*j0(WALL_ROOTS))**2
        coeff = amp*np.sinh(lam*min(a, z))*np.cosh(lam*(B-max(a, z)))/(lam*np.cosh(lam*B))
        if z < a:
            dz = amp*np.cosh(lam*z)*np.cosh(lam*(B-a))/np.cosh(lam*B)
            dz0 = 4/c**2
        else:
            dz = -amp*np.sinh(lam*a)*np.sinh(lam*(B-z))/np.cosh(lam*B)
            dz0 = 0.
        v = 2*(z > a) + dz0*r*r/2 + dz @ (r*j1(lam*r)/lam)
        ur = coeff @ (-lam*j1(lam*r))
        uz = dz0 + dz @ j0(lam*r)
        urz = dz @ (-lam*j1(lam*r))
        uzz = coeff @ (lam**2*j0(lam*r))
    return np.array([v, r*uz, -r*ur, uz+r*urz, r*uzz, -r*urz])


def test_point(r, z, a, B, c):
    """5D vertical Dirichlet expansion. Measure actual endpoints and the two deficits."""
    n = np.arange(1, MODES+1)
    k = n*np.pi/(2*B)
    gamma = 0. if np.isinf(c) else k1(k*c)/i1(k*c)
    R = 2*k/r*(k1(k*r)-gamma*i1(k*r))
    Rr = -2*R/r - 2*k**2/r*(k0(k*r)+gamma*i0(k*r))
    Rrr = k*k*R - 3*Rr/r
    phi = np.sin(k*(B+z))
    phiz = k*np.cos(k*(B+z))
    coeff = np.array([R*phi, Rr*phi, R*phiz, Rrr*phi,
                      Rr*phiz, -k*k*R*phi])/B
    moment = 2*np.sin(k*B)*np.sin(k*a)/k
    I, Ir, Iz, Irr, Irz, Izz = coeff @ moment
    v = np.array([2-r*r*I, -2*r*I-r*r*Ir, -r*r*Iz, -2*I-4*r*Ir-r*r*Irr,
                  -2*r*Iz-r*r*Irz, -r*r*Izz])
    ref = original(r, z, a, B, c)
    field_error = np.max(np.abs(v-ref)/(1+np.abs(ref)))
    assert field_error < 2e-9, (v, ref)
    # Check both translated poles directly using vertical modes, without using I_z.
    def amp(height, pole):
        return R @ (np.sin(k*(height+B))*np.sin(k*(pole+B)))/B
    A = amp(z-B, B-a) + amp(z-B, a-B)
    assert abs(A+Iz) < 1e-10*(1+abs(A))
    if a == B:
        assert abs(amp(z-B, 0)+Iz) > 0.45*abs(A)  # removing one pole must fail
    for pole in (0., 0.37*a, 0.85*a):
        pair = amp(z, pole)+amp(z, -pole)
        translated = amp(z-pole, 0)+amp(z+pole, 0)
        assert abs(pair-translated) < 2e-11*(1+abs(pair))
    p = -v[1]/v[2]
    mu = -2/r
    tangent_hessian = v[3]+2*p*v[4]+p*p*v[5]
    assert abs((Ir+p*Iz)/I-mu) < 2e-10
    f0, fr, fz, frr, frz, fzz = coeff
    df = fr+p*fz
    ddf = frr+2*p*frz+p*p*fzz

    def evaluate(y):
        # Evaluate from the nearer end, to avoid subtracting two close primitives.
        # s is +1 on the left half and -1 on the right half.
        s = np.where(y <= 0, 1., -1.)
        parity = np.where(s[None, :] > 0, 1., (-1.)**(n[:, None]+1))
        K = k[:, None]
        t = B+s*y
        psi = parity*np.sin(K*t)
        psiy = s*parity*K*np.cos(K*t)
        lo = B-a
        primitive = (s*parity*2*np.sin(K*(t+lo)/2)*np.sin(K*(t-lo)/2)/K)
        f = f0 @ psi
        assert np.all(f > 0)
        b = ((mu*f0-df) @ primitive)/f
        first = df @ psi + b*(f0 @ psiy)
        second = ddf @ psi + 2*b*(df @ psiy) - b*b*((k*k*f0) @ psi)
        bp = mu-first/f
        point = (4/3)*first**2/f-second
        square = (2/3)*f*(bp-1/r)**2
        return b, bp, point, square

    b, bp, point, square = evaluate(a*NOD)
    part1, part2 = (a*r*r)*(WEI @ np.array([point, square]).T)
    assert part2 > 0 and part1 > -1e-8 and tangent_hessian > 0
    split_error = abs(part1+part2-tangent_hessian)/(1+abs(tangent_hessian))
    assert split_error < 2e-9
    endpoint_error = 0.
    if a == B:
        y = a*np.array([-1., 1.])
        inward = y*(1-1.e-5)
        b, bp, _, _ = evaluate(inward)
        slopes = np.array([k, (-1.)**n*k])  # signed derivatives in y
        target = (mu-(slopes @ df)/(slopes @ f0))/2
        deviations = np.array([b/(inward-y), bp])-target
        endpoint_error = np.max(np.abs(deviations)/(1+np.abs(target)))
        assert endpoint_error < 2e-7
    return field_error, split_error, endpoint_error, p


def run():
    # Elementary orthogonality control and a miscounted image pair.
    odd = np.cos(np.pi*NOD/2)
    assert abs(WEI @ odd-4/np.pi) < 1.e-12
    assert abs(WEI @ (odd*odd)-1.) < 1.e-12
    rare = (0.4, 0.65, 1., 1., np.inf)
    assert np.max(abs(original(*rare, images=0)-original(*rare))) > 0.1
    rows = []
    # r, z, alpha, beta. Includes folds, near-plate poles and initially rising lines.
    for B in (0.8, 1.7):
        for c in (1.4*B, np.inf):
            for rr, zz, aa in ((.31, .83, .22), (.62, .28, .72), (.37, .6, .4),
                               (.43, .24, 1.), (.69, .8, 1.), (.51, .38, .06),
                               (.25, .35, .68), (.77, .61, .21)):
                rows.append(test_point(B*rr, B*zz, B*aa, B, c))
    rows = np.array(rows)
    assert rows[:, 3].min() < 0 < rows[:, 3].max()
    print(len(rows), "points. Both slope signs present.")
    for name, value in zip(("field", "split", "endpoint"), rows.max(axis=0)[:3]):
        print(name, "max scaled discrepancy", "%.9g" % value)


if __name__ == '__main__':
    run()

