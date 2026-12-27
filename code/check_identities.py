#!/usr/bin/env python3
"""Exact checks for the elliptic proof. Run with Python 3 and SymPy 1.14."""
from sympy import Function, Matrix, Rational, cancel, diff, hessian, sqrt, symbols

r = symbols("r", positive=True)
z, a, m = symbols("z a m", real=True)
coords = (r, z)


def zero(name, residual):
    reduced = cancel(residual)
    if reduced != 0:
        raise AssertionError(f"{name}: {reduced}")
    print(f"OK  {name}")


def lap(f, horizontal_dimension):
    return (diff(f, r, 2) + (horizontal_dimension - 1) * diff(f, r) / r
            + diff(f, z, 2))


def tangent(v):
    return Matrix([diff(v, z), -diff(v, r)])


def curvature(v):
    vr, vz = diff(v, r), diff(v, z)
    return diff(v, r, 2)*vz**2 - 2*diff(v, r, z)*vr*vz + diff(v, z, 2)*vr**2


def check_local_control():
    # A harmonic potential on a patch away from the axis. This is not the
    # cylinder Green solution. Its lifted level surfaces are paraboloids.
    from sympy import log
    u, v = -log(r) - z, z - r**2/2
    H = (1 - v/2)/r**2
    zero("control harmonicity", lap(u, 2))
    zero("control first stream equation", diff(v, r) - r*diff(u, z))
    zero("control second stream equation", diff(v, z) + r*diff(u, r))
    zero("control lifted harmonicity", lap(H, 4))
    zero("control K = -1", curvature(v) + 1)


def check_cylinder_identities():
    u = Function("u")(r, z)
    H = Function("H")(r, z)
    # K only uses derivatives through order two. A quadratic with free
    # coefficients realizes every such jet, without dummy derivative indices.
    b, d, rr, rz, zz = symbols("b d rr rz zz")
    v0 = b*r + d*z + rr*r**2/2 + rz*r*z + zz*z**2/2
    beta, L = symbols("beta L", positive=True)
    at_scaled = {r: beta*r, z: beta*z}
    zero("scaling of K", curvature(L/beta*v0.subs(at_scaled))
         - L**3*beta*curvature(v0).subs(at_scaled))
    zero("closed stream form", diff(r*diff(u, z), z)
         + diff(r*diff(u, r), r) - r*lap(u, 2))
    zero("derivative lift for A", lap(-diff(u, r)/r, 4) + diff(lap(u, 2), r)/r)
    # Horizontal dimension zero here denotes the formal stream operator.
    zero("stream lift for H", lap(2 - 2*r**2*H, 0) + 2*r**2*lap(H, 4))
    zero("three-dimensional barrier", lap(r**2 + 5 - 2*(z - 1)**2, 2))

    d = z - a
    R = sqrt(r**2 + d**2)
    v = m*(1 + d/R)
    zero("pole radial derivative", diff(v, r) - r*diff(m/R, z))
    zero("pole height derivative", diff(v, z) + r*diff(m/R, r))
    zero("inner side of endpoint", v/(2*r**2) - m/(2*R*(R - d)))
    zero("outer side for m = 1", (1 - v.subs(m, 1)/2)/r**2 - 1/(2*R*(R+d)))
    zero("inverse cube primitive", diff(d/(r**2 * R), z) - 1/R**3)
    B = 2 - z**2 + R**(-3) + (r**2 + (z+a)**2)**(-Rational(3, 2))
    zero("five-dimensional barrier Laplacian = -2", lap(B, 4) + 2)


def check_comparison():
    f = Function("f")(r, z)
    grad2 = diff(f, r)**2 + diff(f, z)**2
    zero("reciprocal square chain rule in dimension five",
         lap(f**(-2), 4) + 2*lap(f, 4)/f**3 - 6*grad2/f**4)
    x, y, mu, eps = symbols("x y mu eps", positive=True)
    g = symbols("g", nonnegative=True)
    # g denotes the squared length of p. Use only moving endpoints in the trace.
    for values in ((x, y), (x,)):
        D = sum(values)/2
        G = mu*D
        lhs = 3*mu**2*g/G + eps*G**3
        rhs = mu*sum((t/D)**2 * 3*g/t for t in values)/2
        zero(f"strict trace excess with {len(values)} moving", lhs - rhs - eps*G**3)


def check_strictness_and_curvature():
    # Arbitrary 2-jet of F(X+sE(X)) at a fixed X.
    s, f, b, q, lam = symbols("s f b q lam")
    w = b - lam*f
    scaled = (f + b*s + q*s**2/2)/(1 + lam*s)
    U = scaled**(-2)
    zero("scaled first variation", diff(scaled, s).subs(s, 0) - w)
    zero("scaled second variation", diff(scaled, s, 2).subs(s, 0) - q + 2*lam*w)
    P = -(diff(U, s, 2) + 2*lam*diff(U, s)).subs(s, 0)/2
    zero("harmonic combination of variations", P - q/f**3 + 3*w**2/f**4)

    F = Function("F")(r, z)
    Y = F/r
    v = 2 - 2/Y**2
    e = tangent(v)
    zero("tangent derivative of Y", e.dot(Matrix([diff(Y, r), diff(Y, z)])))
    zero("full meridian curvature identity",
         curvature(v) - 4*e.dot(hessian(F, coords)*e)/(r*Y**3))


if __name__ == "__main__":
    check_local_control()
    check_cylinder_identities()
    check_comparison()
    check_strictness_and_curvature()
