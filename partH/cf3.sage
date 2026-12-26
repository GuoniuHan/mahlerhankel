# cf3.sage -- the continued fraction of Gbar = rho^(-1/2) over F_3 (b = 3), as an EXACT finite certificate.  Defines functions only.
#   Modulo 3, G(x^3) = G(x)^3, so G = rho G^3 and rho Gbar^2 = 1.  F(z) = sum_m g_m z^(-m-1) (for f = x^s G: the coefficients of f)
#   is a quadratic irrationality over F_3(z) when rhobar is not a square; its continued fraction runs through finitely many states (P, Q),
#   so a repeated state PROVES the (ultimate) periodicity.  H_n(f) is prime to 3 exactly when n is the degree s_j of a convergent denominator
#   (Han 2016, Thm 2.1).
_F3x = PolynomialRing(GF(3), 'z')


def rho_bar3(rho):
    return _F3x([int(c) % 3 for c in rho])


def quad_period(sigma, s=0, maxsteps=20000):
    """For Gbar^2 = 1/sigma (sigma in F_3[z], sigma(0) = 1): the degrees of the partial quotients a_1, a_2, ... of
    F(z) = sum_m f_m z^(-m-1), f = x^s Gbar, as {'pre': [...], 'per': [...]} (exact), or None if Gbar is rational (sigma a square)
    or no repetition is found."""
    R = sigma.parent()
    z = R.gen()
    d = sigma.degree()
    star = sigma.reverse()                  # monic up to a unit, degree d
    star = star / star.leading_coefficient()
    if star.is_square() or sigma.is_square():
        return None
    e = max(0, 2 * s + 2 - d)
    D = z ** (d - 2 * s - 2 + 2 * e) * star
    Q = z ** e * star
    P = R(0)
    h = D.degree() // 2
    S = PowerSeriesRing(R.base_ring(), 't', default_prec=h + 2)
    r = S(D.reverse()).add_bigoh(h + 1).sqrt()
    if r[0] != 1:
        r = -r
    fl = R([r[h - i] for i in range(h + 1)])
    seen, inc = {}, []
    for step in range(maxsteps):
        a = (P + fl) // Q
        if step:
            if (P, Q) in seen:
                j = seen[(P, Q)]
                return {'pre': inc[:j], 'per': inc[j:]}
            seen[(P, Q)] = len(inc)
            inc.append(int(a.degree()))
        P = a * Q - P
        Q = (D - P ** 2) // Q
    return None


def s_list(qp, N):
    """The s_j <= N (n with H_n prime to 3), from quad_period."""
    out, n, i = [0r], 0r, 0r
    pre, per = qp['pre'], qp['per']
    while n <= N:
        n += pre[i] if i < len(pre) else per[(i - len(pre)) % len(per)]
        out.append(n)
        i += 1r
    return [x for x in out if x <= N]
