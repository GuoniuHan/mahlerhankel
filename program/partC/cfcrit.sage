# cfcrit.sage -- Theorem C2 of Part C of the paper as an algorithm: rho = 1 + 2^t sigma (rho = 1 mod 2), f = (G-1)/x.  Defines functions only.
#   psi = sum_k sigbar(x^(2^k)) in F_2[[x]], read at x = 1/z; its continued fraction [0; a_1, a_2, ...] over F_2[z],
#   q_j, p_j the convergents, s_j = deg q_j.  H_n(f) = 2^(tn) H_n(g), g = (G-1)/(2^t x).
#   H_n(g) odd  iff  n = s_j;   gaps s_j < n < s_(j+1);   H_(s_j+1)(g) = 2 D_j mod 4,
#   D_j = A/2 + <z q q', sigbar> + [t=1] <p^2, sigbar>,   A = <Q^2, sigma> mod 4,  Q = 0/1 lift of q_j,
#   <F, S> = sum_m S_m [z^(m-1)] F.
F2 = GF(2)
Pz = PolynomialRing(F2, 'z'); zz = Pz.gen()
Fz = Pz.fraction_field()
LW = LaurentSeriesRing(F2, 'w', default_prec=600); ww = LW.gen()

def _to_w(f):
    f = Fz(f)
    n, d = f.numerator(), f.denominator()
    nw = sum((ww ** (n.degree() - i) for i in n.exponents()), LW(0))
    dw = sum((ww ** (d.degree() - i) for i in d.exponents()), LW(0))
    return nw / dw * ww ** (d.degree() - n.degree())

class QuadCF:
    """The continued fraction of psi(1/z) over F_2[z], with psi^2 + psi = sigbar(1/z), computed exactly in F_2(z)(psi)."""
    def __init__(self, sb, maxsteps=400):
        # sb = [sigbar_1, ..., sigbar_d] (0/1)
        self.sb = list(sb)
        d = len(sb)
        self.c = Fz(sum(zz ** (d - i) for i in range(1, d + 1) if sb[i - 1])) / zz ** d   # sigbar(1/z)
        M = 500
        psiw = LW(0)
        for i in range(1, d + 1):
            if sb[i - 1]:
                k = 0
                while i * 2 ** k < M:
                    psiw += ww ** (i * 2 ** k); k += 1
        self.psiw = psiw.add_bigoh(M)
        # complete quotients zeta_j = a + b psi; zeta_0 = psi
        seen = {}
        a, b = Fz(0), Fz(1)
        self.quot = []                 # a_0 = 0, a_1, ...
        for j in range(maxsteps):
            key = (a, b)
            if key in seen:
                self.pre, self.per = seen[key], j - seen[key]
                break
            seen[key] = j
            assert (b.numerator().degree() - b.denominator().degree()) < M - 100
            e = _to_w(a) + _to_w(b) * self.psiw
            assert e.prec() > 20, 'precision'
            fl = Pz(sum((zz ** (-ex) for ex in e.exponents() if ex <= 0), Pz(0)))
            self.quot.append(fl)
            a = a - Fz(fl)
            if a == 0 and b == 0:
                raise ValueError('rational')
            nrm = a * a + a * b + b * b * self.c          # (a + b psi)^(-1) = (a + b + b psi)/N
            if nrm == 0:
                raise ValueError('rational')
            a, b = (a + b) / nrm, b / nrm
        else:
            raise ValueError('no period found')
        # quot[j] = a_j for j < pre + per;  a_j = quot[pre + (j - pre) % per] for j >= pre
    def a(self, j):
        if j < self.pre + self.per:
            return self.quot[j]
        return self.quot[self.pre + (j - self.pre) % self.per]
    def degs(self):
        return [self.quot[j].degree() for j in range(1, self.pre + self.per)]


def _lowbits(P, N):
    return tuple(int(P[i]) for i in range(N))

def _mulmod(A, B, N):           # A, B tuples of bits (len N), product mod z^N over F_2
    r = [0] * N
    for i, x in enumerate(A):
        if x:
            for k in range(N - i):
                if B[k]:
                    r[i + k] = 1 - r[i + k]
    return tuple(r)

def _addmod(A, B):
    return tuple(x ^^ y for x, y in zip(A, B))

def Dval(t, sigma, q, p):
    """D_j from the low bits q, p (tuples of length N >= deg sigma) and sigma = [sigma_1, ..., sigma_N] (integers)."""
    N = len(sigma)
    sb = [s % 2 for s in sigma]
    # A = <Q^2, sigma> mod 4
    A = 0
    for m in range(1, N + 1):
        if sigma[m - 1] % 4:
            c = sum(q[i] * q[m - 1 - i] for i in range(m))
            A += sigma[m - 1] * c
    A %= 4
    assert A % 2 == 0, "A odd"
    v = A // 2
    qo = tuple(q[i] if i % 2 else 0 for i in range(N))
    qqo = _mulmod(q, qo, N)
    v += sum(sb[m - 1] * qqo[m - 1] for m in range(1, N + 1))
    if t == 1:
        v += sum(sb[m - 1] * p[(m - 1) // 2] for m in range(1, N + 1, 2))
    return v % 2

_CF = {}
def cf_of(sb):
    sb = list(sb)
    while sb and sb[-1] == 0:
        sb.pop()
    key = tuple(sb)
    if key not in _CF:
        _CF[key] = QuadCF(key)
    return _CF[key]

def analyse(t, sigma, maxstates=10 ** 6):
    """Exact analysis of rho = 1 + 2^t sigma (sigma = [sigma_1..sigma_N], sigbar != u^2+u).
    Returns dict: degs (partial quotient degrees, pre, per), maxdeg, D values on the eventual cycle and transient,
    ok = (all deg a_j <= 3 and all D_j = 1 at gaps)."""
    N = len(sigma)
    while N and sigma[N - 1] == 0:
        N -= 1
    sigma = list(sigma[:N])
    cf = cf_of([s % 2 for s in sigma])
    zero = tuple([0] * N)
    one = tuple([1] + [0] * (N - 1))
    # q_{-1} = 0, q_0 = 1, p_{-1} = 1, p_0 = 0
    qm, q, pm, p = zero, one, one, zero
    seen = {}
    j = 0
    Ds = []           # (j, deg a_{j+1}, D_j)
    while True:
        pos = j if j < cf.pre else cf.pre + (j - cf.pre) % cf.per
        key = (pos, q, qm, p, pm)
        if key in seen:
            break
        seen[key] = j
        aj1 = cf.a(j + 1)
        dg = aj1.degree()
        if dg >= 2:
            Ds.append((j, dg, Dval(t, sigma, q, p)))
        A1 = _lowbits(aj1, N)
        q, qm = _addmod(_mulmod(A1, q, N), qm), q
        p, pm = _addmod(_mulmod(A1, p, N), pm), p
        j += 1
        if j > maxstates:
            raise ValueError('too many states')
    maxdeg = max(cf.degs())
    ok = maxdeg <= 3 and all(D == 1 for (_, _, D) in Ds)
    return dict(ok=ok, maxdeg=maxdeg, Ds=Ds, cycle_start=seen[key], cycle_len=j - seen[key], cf=cf)

def predicted_law(t, sigma, nmax):
    """[nu_2(H_n(f)) for n = 1..nmax] when the law of excess <= 1 holds (analyse(...)['ok']): t n + [n is a gap]."""
    cf = cf_of([s % 2 for s in sigma])
    S = {0}; s = 0; j = 1
    while s <= nmax:
        s += cf.a(j).degree(); S.add(s); j += 1
    return [t * n + (0 if n in S else 1) for n in range(1, nmax + 1)]
