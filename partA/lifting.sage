# lifting.sage -- the decision procedure of paper M3 (and Part A of the paper), in exact arithmetic.
# Loading this file only defines functions (hfrac.sage must have been loaded before).
#
# rho in Z[x] (list of coefficients), rho(0) = 1, r = rho mod 2 of degree <= 2; h = 1 if deg r <= 1, h = 2 if deg r = 2.
# certify(rho) returns the data of the class and Theta_c(rho) in F_2(y) for every gap class c;
# if every P_c is injective, the law nu_2(H_n(G)) = n - h + [n - h is a gap] (n >= h) holds iff all Theta_c(rho) = 0.
# The only non-exact step is the GUESS of the period of the H-fraction; the guess is then PROVED (check_H).

F2 = GF(2)
Px = PolynomialRing(F2, 'x'); x = Px.gen(); Fx = Px.fraction_field()
Py = PolynomialRing(F2, 'y'); y = Py.gen(); Fy = Py.fraction_field()
PX = PolynomialRing(Fy, 'X'); X = PX.gen()
PQ = PolynomialRing(QQ, 't'); t = PQ.gen(); FQ = PQ.fraction_field()


def red2(f):
    """reduction modulo 2 of f in Q(t), integral for the Gauss valuation."""
    f = FQ(f)
    if f == 0:
        return Fx(0)
    N, D = f.numerator(), f.denominator()
    vN, vD = min(c.valuation(2) for c in N if c), min(c.valuation(2) for c in D if c)
    assert vN >= vD, "not 2-integral"
    N, D = N / QQ(2) ** vD, D / QQ(2) ** vD
    return Fx(Px([F2(c) for c in N])) / Fx(Px([F2(c) for c in D]))


# ---------------------------------------------------------------- the Mahler equation of the grafted series
def mahler(rho):
    """h, r and (A0,A1,A2,A3) in R[t]:  A0 + A1 Phi + A2 Phi(x^2) + 2 A3 Phi Phi(x^2) = 0."""
    rh = PQ(rho)
    r = Px([F2(c) for c in rho])
    assert rh[0] == 1 and r.degree() <= 2
    c1 = rh[1]
    E1 = PQ((1 - c1 * t ** 2 - rh * (1 - c1 * t)) / t ** 2)
    if r.degree() <= 1:
        return 1, r, (E1 / 2, rh, -t ** 2, PQ(0))
    g = PowerSeriesRing(QQ, 's', default_prec=4); s = g.gen()
    Gi = ~(g(list(rh)[:4]).add_bigoh(4) * (1 + c1 * s ** 2).add_bigoh(4))       # 1/G modulo x^4
    p, f11 = -Gi[2], -Gi[3]
    u = -f11 / p
    l, l2 = 1 + u * t, 1 + u * t ** 2
    A2 = t ** 2 * (rh * p + E1 * l)
    A0 = PQ((t ** 2 * p * l - l2 * (rh * p + E1 * l)) / (2 * t ** 2))
    return 2, r, (A0, l2 * E1 - t ** 2 * p, A2, -t ** 4 * E1)


def phibar(h, r, C, N):
    """first N coefficients of the solution of x^(2h) F^2 + r F + C = 0 over F_2."""
    f = []
    for n in range(N):
        v = C[n]
        if n >= 2 * h and (n - 2 * h) % 2 == 0:
            v += f[(n - 2 * h) // 2]
        for i in (1, 2):
            if n >= i:
                v += r[i] * f[n - i]
        f.append(F2(v))
    return f


# ---------------------------------------------------------------- the periodic H-fraction
class HF:
    def __init__(self, data, p):
        self.p = p
        self.k = k = [data[j][0] for j in range(p)]
        self.U = [PQ([ZZ(c) for c in data[j][1]]) for j in range(p)]                  # lift with coefficients 0, 1
        self.e = [k[j - 1] + k[j] + 2 for j in range(p)]
        self.T = sum(k) + p
        self.s = [sum(k[:j]) + j for j in range(p + 1)]
        self.gaps = [c for c in range(p) if k[c] >= 1]
        self.kp = k[p - 1] + 2
        Q, P = {-1: PQ(0), 0: PQ(1)}, {0: PQ(0), 1: t ** k[0]}
        for j in range(2 * p):
            Q[j + 1] = self.U[j % p] * Q[j] + t ** self.e[j % p] * Q[j - 1]
            if j >= 1:
                P[j + 1] = self.U[j % p] * P[j] + t ** self.e[j % p] * P[j - 1]
        Pm = P[p - 1]
        # the equation of the lift Gamma over Z[x]:  q2 Gamma^2 + q1 Gamma + q0 = 0
        self.q = (-P[p], Q[p] - t ** self.kp * Pm, t ** self.kp * Q[p - 1])
        b = lambda A: Px([F2(c) for c in A])
        self.Q = {j: b(Q[j]) for j in Q}
        self.qb = tuple(b(A) for A in self.q)
        self.a = self.qb[1]
        assert self.a == b(Q[p] + t ** self.kp * Pm) and self.a[0] == 1
        E = 0
        while all(i % 2 ** (E + 1) == 0 for i in self.a.exponents()) and self.T % 2 ** (E + 1) == 0:
            E += 1
        self.E, self.m = E, 2 ** E
        self.T1 = self.T // self.m
        self.a1 = Px({i // self.m: 1 for i in self.a.exponents()})


def find_H(h, r, C, N=600):
    R2 = PowerSeriesRing(F2, 'q', default_prec=N)
    data = [(ZZ(k), list(U.padded_list(k + 2))) for (v, k, U) in h_fraction(R2(phibar(h, r, C, N), prec=N), N)]
    n = len(data)
    for p in range(1, n // 3 + 1):
        if all(data[j] == data[j + p] for j in range(n - p)):
            return HF(data, p)
    return None


# ---------------------------------------------------------------- L = F_2(x) + F_2(x) Gammabar, elements = pairs
class Lfield:
    def __init__(self, H):
        self.c0 = Fx(H.qb[0]) / H.qb[2]                      # Gb^2 = c0 + c1 Gb
        self.c1 = Fx(H.qb[1]) / H.qb[2]

    def mul(self, u, v):
        w = u[1] * v[1]
        return (u[0] * v[0] + w * self.c0, u[0] * v[1] + u[1] * v[0] + w * self.c1)

    def half(self, u, b):
        """u^[b]: Gb = (Gb^2 + c0)/c1, hence u0 + u1 Gb = (u0 + u1 c0/c1) + (u1/c1) Gb^2."""
        return (half(u[0] + u[1] * self.c0 / self.c1, b), half(u[1] / self.c1, b))


def half(f, b):
    f = Fx(f)
    D = f.denominator()
    g = f.numerator() * D
    return Fx(Px({(i - b) // 2: 1 for i in g.exponents() if i % 2 == b})) / D


def add(u, v):
    return (u[0] + v[0], u[1] + v[1])


# ---------------------------------------------------------------- the right-hand side S of  r D + x^(2h) D^2 = S
def rhs(H, L, A):
    q0, q1, q2 = [FQ(c) for c in H.q]
    red = lambda pol: _reduce(pol, q0, q1, q2)               # polynomial in Gamma -> pair over Q(t)
    sq = lambda f: PQ(f)(t ** 2)
    A0, A1, A2, A3 = A
    first = red([A0, A1, A2])                                # (A0 + A1 Gamma + A2 Gamma^2)/2
    S = (red2(first[0] / 2), red2(first[1] / 2))
    fro = red([sq(H.q[0]), 0, sq(H.q[1]), 0, sq(H.q[2])])    # a^2 Theta = (q0(x^2) + q1(x^2) Gamma^2 + q2(x^2) Gamma^4)/2
    Th = tuple(red2(c / 2) / Fx(H.a) ** 2 for c in fro)
    A2b = red2(A2)
    S = add(S, (A2b * Th[0], A2b * Th[1]))
    cub = red([0, 0, 0, A3])                                 # A3 Gamma Gamma(x^2) = A3 Gamma^3 modulo 2
    return add(S, (red2(cub[0]), red2(cub[1])))


def _reduce(pol, q0, q1, q2):
    pol = [FQ(c) for c in pol]
    while len(pol) > 2:
        c = pol.pop()
        pol[-1] -= c * q1 / q2
        pol[-2] -= c * q0 / q2
    return tuple(pol + [FQ(0)] * (2 - len(pol)))


# ---------------------------------------------------------------- everything
def injective(al):
    v = [None if c == 0 else c.numerator().valuation() - c.denominator().valuation() for c in al]
    idx = [k for k in range(len(v)) if v[k] is not None]
    for k in idx:
        for l in idx:
            if k < l and (v[k] - v[l]) % (2 ** l - 2 ** k) == 0:
                d = (v[k] - v[l]) // (2 ** l - 2 ** k)
                if d >= 0:
                    vals = [v[i] + 2 ** i * d for i in idx]
                    if vals.count(min(vals)) > 1:
                        return False
    return True


def certify(rho, H=None, relation=True):
    """None if no period is found; else a dictionary with H, h, r, inj, alpha, Theta = {c: Theta_c(rho)}."""
    h, r, A = mahler(rho)
    Cb = red2(A[0]).numerator()
    assert red2(A[1]) == r and red2(A[2]) == x ** (2 * h)
    if H is None:
        H = find_H(h, r, Cb)
    if H is None:
        return None
    L = Lfield(H)
    # check_H: Gammabar satisfies x^(2h) F^2 + r F + C = 0, whose solution in F_2[[x]] is unique
    assert (Cb + x ** (2 * h) * L.c0, r + x ** (2 * h) * L.c1) == (0, 0), "the guessed H-fraction is wrong"
    res = dict(h=h, r=r, H=H)
    if max(H.k) > 2:
        res['ok'] = False
        return res
    T1, m = H.T1, H.m
    V = (1 + y) ** 2 * X ** T1 + y * H.a1(X)
    if H.a1.degree() >= T1 or gcd(V, V.derivative()) != 1:
        res['ok'] = False
        return res
    res['ok'] = True
    K = PX.quotient(V)
    ev0 = lambda f: K(f.numerator()(X)) * ~K(f.denominator()(X))
    # value of Gammabar at a root xi of V: Gb = (theta + Q_p)/(x^kp Q_{p-1}), theta(xi) = xi^T / y^m
    GbK = (K(X) ** H.T / Fy(y) ** m + ev0(Fx(H.Q[H.p]))) * ~ev0(Fx(H.qb[2]))
    ev = lambda u: ev0(u[0]) + ev0(u[1]) * GbK
    tr = lambda u: Fy(u.matrix().trace())
    S = rhs(H, L, A)
    kap = tuple(x ** (2 * h) * c / Fx(r) ** 2 for c in S)
    kapK = ev(kap)
    # Z^<e'> = A Lambda + B
    AB = {}
    for ep in range(m):
        Aa, Bb = Fx(r) / x ** (2 * h), (Fx(0), Fx(0))
        for b in [0] + [(ep >> i) & 1 for i in range(H.E)]:
            Bb = add(L.half((Aa * kap[0], Aa * kap[1]), b), L.half(Bb, b))
            Aa = half(Aa, b)
        AB[ep] = (Aa, Bb)
    res.update(alpha={}, inj={}, Theta={}, m={}, nu={}, kapK=kapK, V=V, tr=tr, K=K, L=L, kap=kap)
    dVi = ~K(V.derivative())
    for c in H.gaps:
        sc = H.s[c]; eps = sc % m; sp = sc // m
        Rc = H.Q[c + H.p] + H.a * H.Q[c]
        assert Rc == 0 or Rc.valuation() >= sc + 1
        g = {}
        for n in (x ** H.T * H.Q[c]).exponents():
            g[n] = g.get(n, Fy(0)) + 1
        for n in Rc.exponents():
            g[n] = g.get(n, Fy(0)) + y
        den = ~K(X ** (sp + 1)) * dVi
        mc, nc = K(0), K(0)
        for ep in range(m):
            w = K(sum((gn * X ** ((n + ep - eps) // m) for n, gn in g.items() if (n + ep - eps) % m == 0), PX(0))) * den
            mc += w * ev0(AB[ep][0])
            nc += w * ev(AB[ep][1])
        res['m'][c], res['nu'][c] = mc, tr(nc) + 1 / Fy(1 + y)
        if not relation: continue
        vecs, u = [], mc
        while True:
            vecs.append(vector(Fy, [u.lift()[i] for i in range(T1)]))
            Mx = matrix(Fy, vecs)
            if Mx.rank() < len(vecs):
                al = list(Mx.left_kernel().basis()[0]); break
            u = u ** 2
        al = [Fy(b) / al[-1] for b in al]
        nu = tr(nc) + 1 / Fy(1 + y)
        Th, mk, ks, kl = Fy(0), mc, K(0), kapK
        for k, b in enumerate(al):
            Th += b * (tr(mk * ks) + nu ** (2 ** k))
            mk, ks, kl = mk ** 2, ks + kl, kl ** 2
        res['alpha'][c], res['inj'][c], res['Theta'][c], res['m'][c] = al, injective(al), Th, mc
    return res


def yhalf(f, b):
    """f^[b] for f in F_2(y): f = (f^[0])^2 + y (f^[1])^2."""
    D = f.denominator(); g = f.numerator() * D
    return Fy(Py({(i - b) // 2: 1 for i in g.exponents() if i % 2 == b})) / D


def automaton(D, c, maxstates=20000):
    """The states (u, v) reached from (m_c, nu_c); a state stands for the series Tr(u Lambda) + v, and the operator [b] in y maps
    (u, v) to (u_b, (v + Tr(u kappa))^[b]), where u = u_0^2 + y u_1^2 in K.  Returns (number of states, depth)."""
    K, kapK, T1 = D['K'], D['kapK'], D['H'].T1
    X0 = K(X)
    B = matrix(Fy, [[(X0 ** (2 * i)).lift()[j] for j in range(T1)] for i in range(T1)])       # x^(2i) in the basis x^j
    Bi = ~B
    trv = vector(Fy, [D['tr'](X0 ** j * kapK) for j in range(T1)])                             # Tr(x^j kappa)
    start = (tuple(Fy(D['m'][c].lift()[j]) for j in range(T1)), Fy(D['nu'][c]))
    seen, level, depth = {start}, [start], 0
    while level:
        new = []
        for u, v in level:
            uu = vector(Fy, u); co = uu * Bi; w = v + uu * trv
            for b in (0, 1):
                st = (tuple(yhalf(z, b) for z in co), yhalf(w, b))
                if st not in seen: seen.add(st); new.append(st)
        assert len(seen) < maxstates
        level = new
        if new: depth += 1
    return len(seen), depth


def phi_mod4(rho, h, N):
    """Phi modulo 4, coefficients 0..N-1, from 1/G modulo 64."""
    RP = PowerSeriesRing(Integers(64), 's', default_prec=N + 12); s = RP.gen()
    G = RP(1); k = 0
    while 2 ** k < N + 12:
        G *= RP(sum(Integers(64)(c) * s ** (i * 2 ** k) for i, c in enumerate(rho)), prec=N + 12); k += 1
    Gi = [ZZ(c) for c in (~G).padded_list(N + 8)]
    if h == 1: return [(-Gi[k + 2]) % 64 // 2 % 4 for k in range(N)]
    f = RP([-c for c in Gi[2:]], N + 5)
    P = [ZZ(c) for c in (f[0] * ~f).padded_list(N + 4)]
    return [(-P[k + 2]) % 64 // 2 % 4 for k in range(N)]


def Dvalues(rho, H, h, J):
    """{c: [D_0, ..., D_{J-1}]} (exact: integer computation modulo 4)."""
    N = 2 * H.T * (J + 1) + 2
    R4 = PowerSeriesRing(Integers(4), 's', default_prec=N + 4); s = R4.gen()
    G = R4(0)
    for it in range(N // H.T + 3):
        for j in range(H.p - 1, -1, -1):
            G = s ** H.k[j] / (R4(H.U[j].list()) + s ** (H.k[j] + 2) * G)
    Ph = phi_mod4(rho, h, N); Gm = [ZZ(c) for c in G.padded_list(N)]
    assert all((a - b) % 2 == 0 for a, b in zip(Ph, Gm))
    Z = Px([F2(((a - b) % 4) // 2) for a, b in zip(Ph, Gm)][0::2])
    out = {}; q = [Px(0), Px(1)]
    vals = {c: [] for c in H.gaps}
    U = [Px([F2(z) for z in u]) for u in H.U]; sj = 0
    for j in range(H.p * J):
        if j % H.p in vals:
            M = q[1] * Z.truncate(sj + 1); vals[j % H.p].append(ZZ(M[sj]))
        sj += H.k[j % H.p] + 1
        q = [q[1], U[j % H.p] * q[1] + x ** H.e[j % H.p] * q[0]]
    return vals


def certificate(rho, H=None):
    """(True/False, info): decides the law for rho (hypothesis (H) is checked), by the automaton and finitely many D_j."""
    D = certify(rho, H, relation=False)
    if D is None or not D['ok']: return None, 'hypothesis (H) not satisfied'
    au = {c: automaton(D, c) for c in D['H'].gaps}
    if not au: return True, {}
    val = Dvalues(rho, D['H'], D['h'], 2 ** max(d for n, d in au.values()))
    return all(all(val[c][:2 ** au[c][1]]) for c in au), au


def law(rho, H=None):
    """True/False = the law holds / fails (proved); None = not decided by the theorem."""
    D = certify(rho, H)
    if D is None or not D['ok']:
        return None
    if not all(D['inj'].values()):
        return None
    return all(v == 0 for v in D['Theta'].values())


# ---------------------------------------------------------------- numerical side, for tests only
def numlaw(rho, N):
    """the law up to n = N, from the Hankel determinants of the integer series G modulo 2^(N+60) (only the set of gaps uses the H-fraction)."""
    h, r, A = mahler(rho)
    H = find_H(h, r, red2(A[0]).numerator())
    sset = set()
    s = 0; j = 0
    while s <= N:
        sset.add(s); s += H.k[j % H.p] + 1; j += 1
    M = 2 ** (N + 60)                                     # det modulo M gives the valuation, as long as it is < N + 60
    n0 = 2 * N; g = [1] + [0] * n0; k = 0
    while 2 ** k <= n0:
        e = 2 ** k
        g = [sum(ZZ(c) * g[n - i * e] for i, c in enumerate(rho) if c and i * e <= n) % M for n in range(n0 + 1)]; k += 1
    for n in range(h, N + 1):
        if n == 0: continue
        d = matrix(ZZ, n, n, lambda i, j: g[i + j]).det() % M
        if d == 0 or d.valuation(2) != n - h + (0 if n - h in sset else 1): return False
    return True
