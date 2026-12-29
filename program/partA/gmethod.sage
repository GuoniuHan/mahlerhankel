# gmethod.sage -- the general lifting theorem (Theorem G of Part A of the paper), as an algorithm.
# Loading this file only defines functions.
#
# Setting: rho in Z[x], rho(0) = 1, r = rho mod 2 of degree <= 2, h = 1 (deg r <= 1) or 2 (deg r = 2) grafts,
# Phi = the grafted series, H_n(G) = unit * 2^(n-h) H_{n-h}(Phi).
# If the H-fraction of Phi mod 2 is purely periodic with all k_j <= 2, then for rho' = rho + 4 tau the law
#     nu_2(H_n(G)) = n - h + [n - h is a gap]   (n >= h)
# holds iff, for every gap class c,   sum_i tau_i M_{c,i} = K_c   in F_2(y).

import os
load('../lib/hfrac.sage')

F2 = GF(2)
Px = PolynomialRing(F2, 'x'); x = Px.gen()
Fx = Px.fraction_field()
Py = PolynomialRing(F2, 'y'); y = Py.gen()
Fy = Py.fraction_field()
PX = PolynomialRing(Fy, 'X'); X = PX.gen()


# ------------------------------------------------------------------ the grafted series
def grafted(rho, N):
    """(h, r, Phi mod 8 as a list of N integers in [0, 8))."""
    M = 64
    R = PowerSeriesRing(Integers(M), 't', default_prec=N + 8)
    t = R.gen()
    G, k = R(1), 0
    while 2 ** k < N + 8:
        G *= R(sum(Integers(M)(c) * t ** (i * 2 ** k) for i, c in enumerate(rho)), prec=N + 8)
        k += 1
    Gi = ~G
    r = Px([c % 2 for c in rho])
    h = 1 if r.degree() <= 1 else 2
    c1 = Integers(M)(rho[1] if len(rho) > 1 else 0)
    A = [ZZ(a) for a in (1 - c1 * t - Gi).padded_list(N + 6)]
    assert A[0] % M == 0 and A[1] % M == 0
    if h == 1:
        assert all(a % 2 == 0 for a in A[2:])
        return h, r, [(A[k + 2] // 2) % 8 for k in range(N)]
    f1 = R([A[k + 2] for k in range(N + 4)])
    p = f1[0]
    phi = p * ~f1
    P = [ZZ(a) for a in phi.padded_list(N + 4)]
    assert P[0] % M == 1 and all(a % 2 == 0 for a in P[1:])
    return h, r, [((-P[k + 2]) % M // 2) % 8 for k in range(N)]


def bits(lst, m=2):
    return [a % m for a in lst]


# ------------------------------------------------------------------ the H-fraction mod 2
def hfrac2(Phi2, N):
    R2 = PowerSeriesRing(F2, 'q', default_prec=N)
    F = R2(Phi2, prec=N)
    data = h_fraction(F, N)
    return [(ZZ(k), Px(list(U.padded_list(k + 2)))) for (v, k, U) in data]


def period(data, minrep=3):
    n = len(data)
    for p in range(1, n // minrep + 1):
        if all(data[j] == data[j + p] for j in range(n - p)):
            return p
    return None


class Hdata:
    """The periodic H-fraction of Phi mod 2 and everything derived from it."""

    def __init__(self, data, p):
        self.p = p
        self.k = [data[j][0] for j in range(p)]
        self.U = [None] + [data[j][1] for j in range(p)]          # U[j+1] = U_{j+1}, j = 0..p-1
        k = self.k
        self.e = [k[j - 1] + k[j] + 2 for j in range(p)]          # e_0 = k_{p-1} + k_0 + 2 (periodic)
        self.T = sum(kk + 1 for kk in k)
        self.s = [sum(k[:j]) + j for j in range(2 * p + 1)]
        self.gaps = [c for c in range(p) if k[c] >= 1]
        # Q_j over F_2 (in x), then in the reduced variable
        Q = {-1: Px(0), 0: Px(1)}
        for j in range(0, 3 * p + 2):
            Q[j + 1] = self.Uj(j + 1) * Q[j] + x ** self.ej(j) * Q[j - 1]
        self.Q = Q
        Mt = matrix(Px, [[1, 0], [0, 1]])
        for j in range(p):
            Mt = matrix(Px, [[self.Uj(j + 1), x ** self.ej(j)], [1, 0]]) * Mt
        self.a = Mt.trace()
        assert Mt.det() == x ** (2 * self.T)

    @staticmethod
    def _inpow(P, m):
        return all(i % m == 0 for i in P.exponents())

    def Uj(self, j):
        return self.U[(j - 1) % self.p + 1]

    def ej(self, j):
        return self.e[j % self.p]

    def level(self):
        """the largest E with a in F_2[x^(2^E)] and 2^E | T."""
        E = 0
        while self._inpow(self.a, 2 ** (E + 1)) and self.T % 2 ** (E + 1) == 0:
            E += 1
        return E

    @staticmethod
    def red(P, E):
        """P(x^(1/2^E)) for P in F_2[x^(2^E)]."""
        m = 2 ** E
        assert Hdata._inpow(P, m)
        return Px({i // m: 1 for i in P.exponents()})


# ------------------------------------------------------------------ rational functions: the operators [0], [1]
def half(f, b):
    """f^{[b]} for f in F_2(x) (Laurent allowed):  (N D)^{[b]} / D."""
    f = Fx(f)
    N, D = f.numerator(), f.denominator()
    g = N * D
    return Fx(Px({(i - b) // 2: 1 for i in g.exponents() if i % 2 == b})) / D


def coeffs_of(f, n):
    """first n coefficients of the power series of f in F_2(x) (no pole)."""
    R2 = PowerSeriesRing(F2, 'q', default_prec=n)
    q = R2.gen()
    N, D = f.numerator(), f.denominator()
    return (R2(N.list()) / R2(D.list())).padded_list(n)


# ------------------------------------------------------------------ the algebra K_0 = F_2(y)[X]/V
class Trace:
    def __init__(self, H, E):
        self.H, self.E = H, E
        T, a = H.T // 2 ** E, H.red(H.a, E)
        self.V = (1 + y) ** 2 * X ** T + y * a(X)
        assert gcd(self.V, self.V.derivative()) == 1, "V is not separable"
        self.K = PX.quotient(self.V)
        self.Vp = self.K(self.V.derivative())

    def el(self, f):
        """image in K of f in F_2(x) or F_2(y)[x]."""
        f = Fx(f)
        return self.K(f.numerator()(X)) * ~self.K(f.denominator()(X))

    def tr(self, u):
        return Fy(u.matrix().trace())


# ------------------------------------------------------------------ Theorem G: the data of one gap class
class GapClass:
    """sum_i D_i^{(c)} y^i = Tr( sum_{e'} w_{e'} Z^{<e'>} ),  Z = Delta^{[0]},  Z^{<e'>}_k = Z_{m k + e'},  m = 2^E."""

    def __init__(self, H, Tr, c, h, r):
        self.c, self.H, self.Tr, self.r, self.h = c, H, Tr, r, h
        E = Tr.E
        m = 2 ** E
        sc = H.s[c]
        self.eps = sc % m
        self.sp = (sc - self.eps) // m
        self.Tp = Tp = H.T // m
        Qc, Qcp = H.Q[c], H.Q[c + H.p]
        Rc = Qcp + H.a * Qc                                   # in F_2[x]
        assert Rc == 0 or Rc.valuation() >= sc + 1, ("ord R_c too small", c, Rc, sc)
        g = {}                                                # g = x^T Q_c + y R_c, as {n: coefficient in F_2[y]}
        for n in (x ** H.T * Qc).exponents():
            g[n] = g.get(n, 0) + 1
        for n in Rc.exponents():
            g[n] = g.get(n, 0) + y
        den = ~(Tr.K(X ** (self.sp + 1)) * Tr.Vp)
        self.w = {}
        for ep in range(m):
            poly = sum((Fy(gn) * X ** ((n + ep - self.eps) // m) for n, gn in g.items() if (n + ep - self.eps) % m == 0), PX(0))
            self.w[ep] = Tr.K(poly) * den
        # delta^{[0]<e'>} = A_{e'} lambda + B_{e'}(tau)
        self.A, self.B = {}, {}
        for ep in range(m):
            A = Fx(half(r, 0)) / x ** h
            Bf = (lambda tau: (Fx(half(tau, 0)) + (Fx((tau[1] + tau[2]) * x) if h == 2 else 0)) / x ** h)
            for i in range(E):
                b = (ep >> i) & 1
                Bf = (lambda A0, Bold, b: (lambda tau: half(A0 * Fx(tau) / r, b) + half(Bold(tau), b)))(A, Bf, b)
                A = half(A, b)
            self.A[ep], self.B[ep] = A, Bf
        self.mc = sum((self.w[ep] * Tr.el(self.A[ep]) for ep in range(m)), Tr.K(0))
        # the Frobenius relation  sum_k alpha_k m^(2^k) = 0
        vecs, u = [], self.mc
        while True:
            vecs.append(vector(Fy, u.lift().padded_list(Tp)))
            Mx = matrix(Fy, vecs)
            if Mx.rank() < len(vecs):
                ker = Mx.left_kernel().basis()[0]
                break
            u = u ** 2
        al = list(ker)
        lead = al[-1]
        self.alpha = [Fy(cc) / lead for cc in al]          # alpha_K = 1

    def Bpart(self, tau):
        Tr = self.Tr
        return sum((Tr.tr(self.w[ep] * Tr.el(self.B[ep](tau))) for ep in self.w), Fy(0))

    def P(self, w):
        """P_c(w) for w in F_2(y) or a power series in y."""
        return sum(a * w ** (2 ** k) for k, a in enumerate(self.alpha))

    def M(self, i):
        """M_{c,i}:  P_c(L_c(x^i))."""
        Tr, r = self.Tr, self.r
        tau = Px(x ** i)
        kap = Fx(tau) / r
        tot = Fy(0)
        mk = self.mc
        B = self.Bpart(tau)
        for k, a in enumerate(self.alpha):
            s = sum((Tr.tr(mk * Tr.el(kap ** (2 ** l))) for l in range(k)), Fy(0))
            tot += a * (s + B ** (2 ** k))
            mk = mk ** 2
        return tot

    def injective(self):
        """sufficient test for: P_c is injective on F_2[[y]]: for every integer d >= 0 the minimum of
        ord(alpha_k) + 2^k d is attained once."""
        v = [(a.numerator().valuation() - a.denominator().valuation()) if a != 0 else None for a in self.alpha]
        cands = set()
        idx = [k for k in range(len(v)) if v[k] is not None]
        for k in idx:
            for l in idx:
                if k < l and (v[k] - v[l]) % (2 ** l - 2 ** k) == 0:
                    cands.add((v[k] - v[l]) // (2 ** l - 2 ** k))
        cands = [d for d in cands if d >= 0]
        for d in cands:
            vals = [v[k] + 2 ** k * d for k in idx]
            if vals.count(min(vals)) > 1:
                return False
        return True


def theorem_G(rho0, N=700):
    """All the data of Theorem G for the class of rho0 mod 4."""
    h, r, Phi = grafted(rho0, N)
    data = hfrac2(bits(Phi), N)
    p = period(data)
    if p is None:
        return None
    H = Hdata(data, p)
    if max(H.k) > 2:
        return None
    Tr = Trace(H, H.level())
    gc = [GapClass(H, Tr, c, h, r) for c in H.gaps]
    return dict(h=h, r=r, H=H, Tr=Tr, gaps=gc)


# ------------------------------------------------------------------ numerical side (for checks only)
def lift_gamma(H, N):
    """the periodic continued fraction with the U_j (coefficients 0, 1), over Z/8, N coefficients."""
    R = PowerSeriesRing(Integers(8), 't', default_prec=N + 4)
    t = R.gen()
    Gm = R(0)
    for it in range(N // H.T + 3):
        cur = Gm
        for j in range(H.p - 1, -1, -1):
            U = R(H.U[j + 1].change_ring(ZZ).list())
            cur = t ** H.k[j] / (U - t ** (H.k[j] + 2) * cur)
        Gm = cur.add_bigoh(N + 4)
    return [ZZ(a) for a in Gm.padded_list(N)]


def Dseries(rho, H, N, nterms):
    """{c: [D_i^{(c)}]} from the series Phi of rho (numerical)."""
    h, r, Phi = grafted(rho, N)
    Gm = lift_gamma(H, N)
    assert all((a - b) % 2 == 0 for a, b in zip(Phi, Gm)), "Phi mod 2 is not Gamma mod 2"
    Dl = [((a - b) % 4) // 2 for a, b in zip(Phi, Gm)]
    Z = Dl[0::2]
    out = {}
    for c in H.gaps:
        L = []
        for i in range(nterms):
            j = H.p * i + c
            while j not in H.Q:
                n = max(H.Q)
                H.Q[n + 1] = H.Uj(n + 1) * H.Q[n] + x ** H.ej(n) * H.Q[n - 1]
            s = H.s[c] + H.T * i
            if s >= len(Z):
                break
            Qj = H.Q[j]
            L.append(sum(Z[s - l] for l in Qj.exponents() if l <= s) % 2)
        out[c] = L
    return out


def yseries(f, n):
    """first n coefficients of f in F_2(y) as a power series in y (Laurent part dropped after a check)."""
    f = Fy(f)
    v = f.numerator().valuation() - f.denominator().valuation() if f != 0 else 0
    R = LaurentSeriesRing(F2, 'w', default_prec=n + 10)
    w = R.gen()
    return R(f.numerator()(w)) / R(f.denominator()(w))
