# check.sage -- numerical check used by the examples (NOT part of any proof): exact nu_p(H_n(f)), f = G, (G-1)/x or xG, by lib/hfrac.sage.
def series_f(rho, b, shift, N):
    """Coefficients f_0..f_(N-1) of f:  shift = 0: G;  shift = -1: (G-1)/x;  shift = 1: x G;  G = prod_k rho(x^(b^k))."""
    R = PowerSeriesRing(ZZ, 'x', default_prec=N + 2); x = R.gen()
    G = R(1); k = 1
    while k < N + 2:
        G = G * R(sum(c * x**(i * k) for i, c in enumerate(rho))).add_bigoh(N + 2); k *= b
    g = [G[i] for i in range(N + 2)]
    return [g[m - shift] if m - shift >= 0 else 0 for m in range(N)] if shift >= 0 else [g[m + 1] for m in range(N)]

def valuations(rho, b, shift, p, nmax):
    f = series_f(rho, b, shift, 2 * nmax + 4)
    R = PowerSeriesRing(QQ, 'q', default_prec=2 * nmax + 10); q = R.gen()
    F = sum(QQ(c) * q**i for i, c in enumerate(f)).add_bigoh(2 * nmax + 4)
    out = []
    for n in range(1, nmax + 1):
        h = hankel_det(F, n)
        out.append(h.valuation(p) if h != 0 else Infinity)
    return out
