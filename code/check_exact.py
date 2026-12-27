"""Exact algebra for the harmonic lift, reflection and fixed segment. Run with SymPy."""
import sympy as S


def zero(expr):
    assert S.simplify(expr) == 0, expr


def nonzero(expr):
    assert S.simplify(expr) != 0, expr


def controls():
    x, y, t = S.symbols('x y t', real=True)
    # A polynomial with two simple Dirichlet zeros. Check the actual substitution.
    F = (1 - y**2) * (1 + x*(1 + y) + x**2*y**2)
    I = S.integrate(F, (y, -1, 1))
    mu = (I.diff(x)/I).subs(x, 0)
    n = S.integrate((mu*F - F.diff(x)).subs(x, 0), (y, -1, y))
    b = S.cancel(n/F.subs(x, 0))
    zero(b - (1-y**2)/4)
    for end in (-1, 1):
        zero(b.subs(y, end))
        zero(n.diff(y).subs(y, end))
        nonzero(F.diff(y).subs({x: 0, y: end}))
    varied = F.subs({x: t, y: y+t*b})
    target = I.subs(x, t).diff(t, 2)
    for jacobian, test in ((1+t*b.diff(y), zero), (1, nonzero)):
        calc = (varied*jacobian).diff(t, 2).subs(t, 0)
        test(S.integrate(calc, (y, -1, 1)) - target)
    # Without finite fixed ends the full free line gives equality.
    r, z = S.symbols('r z', positive=True)
    f = (r*r+(y-z)**2)**(-S.Rational(3, 2))
    B = (y-z)/r
    zero(f.diff(r)+(B*f).diff(y)+2*f/r)
    zero(B.diff(y)-1/r)
    # Local equations alone permit negative K.
    u, v = -S.log(r)-z, z-r*r/2
    zero(v.diff(r)-r*u.diff(z))
    zero(v.diff(z)+r*u.diff(r))
    zero(v.diff(r, 2)-v.diff(r)/r+v.diff(z, 2))
    zero(curvature(v, r, z)+1)


def curvature(v, r, z):
    return (v.diff(r, 2)*v.diff(z)**2 - 2*v.diff(r, z)*v.diff(r)*v.diff(z)
            + v.diff(z, 2)*v.diff(r)**2)


def lift_and_pairs():
    r, z, a, beta = S.symbols('r z a beta', positive=True)
    u = S.Function('u')(r, z)
    A = -u.diff(r)/r
    Lu = u.diff(r, 2)+u.diff(r)/r+u.diff(z, 2)
    LA = A.diff(r, 2)+3*A.diff(r)/r+A.diff(z, 2)
    zero(LA+Lu.diff(r)/r)
    nonzero(LA+Lu.diff(r)/r-2*A.diff(r)/r)
    for height, m in ((a, 1), (beta, 2)):
        rho = S.sqrt(r*r+(z-height)**2)
        u, v = m/rho, m*(1+(z-height)/rho)
        zero(v.diff(z)+r*u.diff(r))
        zero(v.diff(r)-r*u.diff(z))
        zero(-u.diff(r)/r-m/rho**3)
    # Translation of the two centered terms. D is arbitrary, with the
    # second reflected term rewritten by antiperiodicity.
    D = S.Function('D')
    F = S.Function('F')
    for height in (a, beta):
        w, y = z-beta, beta-height
        zero(w+y-(z-height))
        zero(w-y+2*beta-(z+height))
        diff_I = (F(z+height)-F(z-height)).diff(z).replace(
            lambda x: isinstance(x, S.Derivative),
            lambda x: D(x.expr.args[0]))
        zero(diff_I+D(w+y)-D(w-y+2*beta))
        nonzero(diff_I+D(w+y)+D(w-y+2*beta))
    # A complete set of parity tests on low vertical eigenfunctions.
    a, z, y = S.symbols('a z y', real=True)
    for n in range(1, 7):
        k = S.Rational(n, 2)*S.pi
        def f(w, s):
            return S.sin(k*(w+1))*S.sin(k*(s+1))
        zero(S.expand_trig(f(z, y)+f(z, -y)-f(z-y, 0)-f(z+y, 0)))
        integral = S.integrate(f(z, y), (y, -a, a))
        zero(S.expand_trig(integral.diff(z)+f(z-1, 1-a)+f(z-1, a-1)))


def contacts():
    # Independent variable t runs along each of five coordinate directions.
    t, eps = S.symbols('t eps', positive=True)
    l, s0, s1 = S.symbols('l s0 s1', positive=True)
    p = S.symbols('p:5', real=True)
    P2 = sum(v*v for v in p)
    L = (l, 1-l)
    for s in ((s0, s1), (0, s1), (s0, 0)):
        H = sum(w*si for w, si in zip(L, s))
        c = [si/H for si in s]
        zero(sum(w*ci for w, ci in zip(L, c))-1)
        if s[0] == 0:
            zero(c[1]-1/(1-l))
        if s[1] == 0:
            zero(c[0]-1/l)
        # No division or differentiation at an individual contact.
        trH = sum(w*ci**2*4*P2/si for w, ci, si in zip(L, c, s) if si != 0)
        zero(trH - 4*P2/H)
        for exponent, test in ((3, zero), (2, nonzero)):
            power = t**(-exponent)
            trace = power.diff(t, 2).subs(t, H)*P2 + power.diff(t).subs(t, H)*trH
            trace_Q = trace + (eps*t**2).diff(t, 2)
            test(trace_Q-2*eps)
    # The unpenalized diagonal contact is a rescaled harmonic function.
    x = S.symbols('x:5', real=True)
    phi = sum((xi/l)**2 for xi in x)**(-S.Rational(3, 2))
    zero(sum((phi/l**3).diff(xi, 2) for xi in x))


def variation():
    t, x, y, b, bp, mu, k = S.symbols('t x y b bp mu k')
    # An unrestricted two-jet in the observation direction and the pole.
    f0, fx, fy, fxx, fxy, fyy = S.symbols('f0 fx fy fxx fxy fyy')
    jet = f0 + fx*x + fy*y + fxx*x**2/2 + fxy*x*y + fyy*y**2/2
    variand = jet.subs({x: t, y: t*b})*(1+t*bp)
    df = fx+b*fy
    ddf = fxx+2*b*fxy+b**2*fyy
    zero(variand.diff(t, 2).subs(t, 0)-ddf-2*bp*df)
    B = b+bp*y
    boundary = (2*B*jet.diff(x)+B**2*jet.diff(y)).diff(y)
    zero(boundary.subs({x: 0, y: 0})-(ddf+2*bp*df-fxx))
    f = S.Function('F')(x, y)
    zero((f**(-S.Rational(1, 3))).diff(x, 2)
         -(4*f.diff(x)**2/(3*f)-f.diff(x, 2))/(3*f**S.Rational(4, 3)))
    core = (1+1/k)*(mu-bp)**2+2*bp*(mu-bp)
    zero(core-k*mu**2/(k-1)+(k-1)/k*(bp+mu/(k-1))**2)
    nonzero(core.subs(k, 3)-3*mu**2/2+2*(bp-mu/2)**2/3)
    # Near a vanishing end, y now denotes signed displacement from it.
    a, A, c, C = S.symbols('a A c C', nonzero=True)
    f, dot = a*y+c*y**2, A*y+C*y**2
    velocity = S.cancel(S.integrate(mu*f-dot, (y, 0, y))/f)
    zero(velocity.subs(y, 0))
    zero(velocity.diff(y).subs(y, 0)-(mu-A/a)/2)
    # Curvature at a general meridian point, with the tangent held fixed.
    r, z, p = S.symbols('r z p')
    I = S.Function('I')(r, z)
    v = 2-r**2*I
    def d(expr):
        return expr.diff(r)+p*expr.diff(z)
    zero(d(d(v)).subs(p, -v.diff(r)/v.diff(z))-curvature(v, r, z)/v.diff(z)**2)
    zero(d(d(v))-r**2*(6*I/r**2-d(d(I)))-4*d(v)/r)


def local_test():
    # Generalized harmonic square test from the report, with symbolic k.
    H, Hr, He, Hre, Hee, lam, k = S.symbols('H Hr He Hre Hee lam k')
    fac = (k+1)/(k*H)
    h = He+k*lam*H
    L = Hee+2*(k+1)*lam*He+k*(k+1)*lam**2*H
    Mre = fac*Hr*He-Hre
    zero(fac*h*Hr-Mre-(Hre+(k+1)*lam*Hr))
    zero(fac*h*h-L-(fac*He**2-Hee))
    nonzero(fac*h*h-(L-2*lam*He)-(fac*He**2-Hee))
    # Check the commutations before imposing harmonicity on an arbitrary jet.
    x, y = S.symbols('x y')
    a, b0 = S.symbols('a b0')
    coords = (x, y)
    E = (a+lam*x, b0+lam*y)
    U = S.Function('U')(x, y)
    def lap(F):
        return sum(F.diff(i, 2) for i in coords)
    def first(F):
        return sum(t*F.diff(i) for t, i in zip(E, coords))
    def second(F):
        return sum(u*v*F.diff(i, j) for u, i in zip(E, coords)
                   for v, j in zip(E, coords))
    zero(lap(first(U))-first(lap(U))-2*lam*lap(U))
    zero(lap(second(U))-second(lap(U))-4*lam*first(lap(U))-2*lam**2*lap(U))
    # In the five-dimensional free kernel the radial Hessian direction is null.
    X = S.symbols('X:5', real=True)
    phi = sum(t**2 for t in X)**(-S.Rational(3, 2))
    Euler = sum(t*phi.diff(t) for t in X)
    zero(Euler+3*phi)
    zero(sum(t*Euler.diff(t) for t in X)-Euler+8*Euler+12*phi)


if __name__ == '__main__':
    for check in (controls, lift_and_pairs, contacts, variation, local_test):
        check()
        print(check.__name__, "passed")

