"""Independent numerical controls on Appendix A. These are tests, not a proof."""
import numpy as np
from scipy.special import i0e, i1e, k0, k1, roots_legendre

IMAGES, QUADRATURE, MODES = 4096, 128, 80
labels = np.arange(-IMAGES, IMAGES+1)
charges = np.where(labels % 2 == 0, 1., -1.)
nodes, weights = roots_legendre(QUADRATURE)


def require(condition, case):
    if not condition:
        raise ValueError(case)


def images(r, z, a, h):
    """Potential and its two derivatives from paired image sources."""
    t = np.asarray(z)[..., None] - 2*h*labels
    up, down = t-a, t+a
    rp = 1/np.hypot(r, up)
    rm = 1/np.hypot(r, down)
    # Evaluate the difference of the reciprocal distances by rationalization.
    delta = 4*a*t*rp**2*rm**2/(rp+rm)
    return np.array([np.sum(charges*f, axis=-1) for f in (
        delta, -r*delta*(rp**2+rp*rm+rm**2), -up*rp**3+down*rm**3)])


def verify(a, h, c):
    k = (np.arange(MODES)+0.5)*np.pi/h
    zq = (nodes+1)*h/2
    # Obtain the wall coefficients directly from a quadrature of the image data.
    g = -images(c, zq, a, h)[1]
    b = np.sin(k[:, None]*zq) @ (weights*g)
    # Independent vertical Green expansion of the unbounded problem.
    p = 4*np.sin(k*a)/h
    known = p*k*k1(k*c)
    coeff_error = np.max(np.abs(b-known))*h*h
    require(coeff_error < 3e-10, (a,h,c,coeff_error))
    M = 4*np.pi/(np.sqrt(3)*c*c)
    d = 7*np.arccos(7/8)/(8*np.pi)*(-np.expm1(-7*k[0]*c/4))
    require(np.all(np.abs(known) <= 2*M*np.exp(-k*c/2)), 'coefficient bound')
    require(np.all(i1e(k*c) >= d*np.exp(-k*c/8)), 'normalizing derivative bound')
    gfit = np.sin(k[:, None]*zq).T @ b
    require(np.max(np.abs(gfit-g))*h*h < 3e-9, 'wall flux')
    # Removing the wall correction must be detectable.
    require(np.max(np.abs(g))*h*h > 1e-5, 'wall sensitivity')
    tests, tails, err = 0, 0, 0.
    for r in (0.25*c, 0.69*c, c):
        y = np.array([0., 0.17*h, 0.44*h, 0.89*h, h, a])
        sin, cos = np.sin(k[:,None]*y), np.cos(k[:,None]*y)
        q = np.exp(-k*(c-r))/i1e(k*c)
        val = b*q*i0e(k*r)/k
        der = b*q*i1e(k*r)
        adj = np.stack([val @ sin, der @ sin, (k*val) @ cos])
        actual = images(r, y, a, h)+adj
        # Evaluate a distinct solution formula using the separated slab kernel.
        u = p*k0(k*r)+known*q*i0e(k*r)/k
        ur = -p*k*k1(k*r)+known*q*i1e(k*r)
        ref = np.stack([u @ sin, ur @ sin, (k*u) @ cos])
        scale = np.array([[h], [h*h], [h*h]])
        err = max(err, float(np.max(np.abs((actual-ref)*scale)/(1+np.abs(ref*scale)))))
        require(err < 5e-9, (a,h,c,r,err))
        require(abs(actual[0,0])*h < 1e-10, 'plate')
        require(abs(actual[2,4])*h*h < 3e-10, 'top')
        if r == c:
            require(np.max(np.abs(actual[1]))*h*h < 5e-9, 'side and rims')
        tests += len(y)
        # Test finite pieces of the omitted tail using exact separated coefficients.
        series = known*q*i0e(k*r)/k
        for n in (0,1,4,12,32,56):
            estimate = 2*M*np.exp(-3*k[n]*c/8)/(d*k[n]*(-np.expm1(-3*np.pi*c/(8*h))))
            require(np.sum(np.abs(series[n:])) <= estimate, (n,a,h,c,r))
            tails += 1
    # Near the source the scaled value measures its coefficient.
    m = 2 if a == h else 1
    radius = 1e-7*min(a,c,h)
    observed = radius*images(radius, a, a, h)[0]
    require(abs(observed-m) < 2e-6, (a,h,c,m,observed))
    return tests, tails, coeff_error, err


if __name__ == '__main__':
    results = [verify(h*height, h, h*radius)
               for h in (0.625,2.25) for height in (0.125,0.6,1.0)
               for radius in (0.5,1.25,3.0)]
    print('Geometries',len(results))
    print('Potential and gradient tests',sum(item[0] for item in results))
    print('Truncated tail bounds checked',sum(item[1] for item in results))
    print('Largest scaled Fourier coefficient error',format(max(item[2] for item in results),'.6g'))
    print('Largest scaled field error',format(max(item[3] for item in results),'.6g'))
    print('PASS. Profile, slab, rims, side flux, both source normalizations and correction bounds.')
