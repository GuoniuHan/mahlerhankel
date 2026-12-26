# cfcritC4.sage -- Theorems C4a and C4b of Part C of the paper as an algorithm (rho = 1 + x mod 2, f = (G-1)/x).  Defines functions only.
#   C4a: rho = (1+x)(1+2 sigma) mod 8, sigma in x Z[x];  psi + psi^2 = sigbar;  omega = (z^2+z) psi(1/z) = [a_0; a_1, a_2, ...] over F_2[z];
#        convergents P_j/q_j (P_j = numerators WITH a_0), s_j = deg q_j;  delta(sigma) = v + v^2 + c sigbar;
#        2 D_j = sum_i sigma_i ([z^(i-3)] Q_j^2 - [z^(i-2)] Q_j^2) + 3 P_j(1) - P_j(0) + 2 sum_(i>=2) v_i q_(j, floor(i/2)-1)   mod 4.
#        law:  v_2(H_n(f)) = n-1 + [n-1 is a gap]   iff  deg a_j <= 3 (j >= 1) and D_j = 1 at every gap.
#   C4b: kappa = (rho-1-x)/2 = kappa_0 + 2 tau, kappa_0 = x^2 or x+x^2+x^3 mod 2: v_2(H_n(f)) = n-1+[n even]  iff  a linear condition on tau mod 2.
F2 = GF(2)
Pz = PolynomialRing(F2, 'z'); zz = Pz.gen(); Fz = Pz.fraction_field()
Zx = PolynomialRing(ZZ, 'x'); xx = Zx.gen()
Py = PolynomialRing(F2, 'y'); yy = Py.gen()

class OmegaCF:
    """omega = (z^2+z) psi(1/z), psi + psi^2 = sigbar.  Complete quotients zeta = A + B psihat, exact in F_2(z)."""
    def __init__(self, sb, maxsteps=2000):
        d = len(sb); M = 400
        self.c = Fz(sum((zz ** (d - i) for i in range(1, d + 1) if sb[i - 1]), Pz(0))) / zz ** d
        co = [0] * M                                    # psi mod x^M
        for i in range(1, d + 1):
            if sb[i - 1]:
                k = i
                while k < M:
                    co[k] = 1 - co[k]; k *= 2
        self.top = Pz(co[::-1])                         # z^(M-1) psihat, truncated: error < 1
        self.M = M
        A, B = Fz(0), Fz(zz ** 2 + zz)
        seen = {}; self.quot = []
        for j in range(maxsteps):
            if (A, B) in seen:
                self.pre, self.per = seen[(A, B)], j - seen[(A, B)]
                return
            seen[(A, B)] = j
            den = lcm(A.denominator(), B.denominator())
            nA, nB = Pz(A * den), Pz(B * den)
            num = nA * zz ** (M - 1) + nB * self.top; dd = den * zz ** (M - 1)
            fl = num // dd
            # the floor is certain if the truncation error (degree < deg nB) cannot change it
            assert nB.degree() - (den.degree() + M - 1) < -100 and (num % dd).degree() - dd.degree() > -100
            self.quot.append(fl)
            A = A - Fz(fl)
            nr = A * A + A * B + B * B * self.c
            A, B = (A + B) / nr, B / nr
        raise ValueError('no period found')
    def a(self, j):
        return self.quot[j] if j < self.pre + self.per else self.quot[self.pre + (j - self.pre) % self.per]

_CF4 = {}
def cf_of_C4(sb):
    sb = tuple(sb)
    if sb not in _CF4: _CF4[sb] = OmegaCF(sb)
    return _CF4[sb]

def rho_sigma(rho):
    """sigma mod 4 as a list [sigma_1, ..., sigma_N] if rho = (1+x)(1+2 sigma) mod 8 with sigma in xZ[x], else None."""
    R = Zx(list(rho)); m = R(-1)
    if m % 8: return None
    q = (R - m) // (1 + xx)
    s = [ZZ(c) % 8 for c in q.list()]                   # 1 + 2 sigma mod 8
    if s[0] != 1 or any(c % 2 for c in s[1:]): return None
    s = [c // 2 for c in s[1:]]
    while s and s[-1] == 0: s.pop()
    return s

def delta_split(s):
    """delta(sigma) = (sigma(x^2)-sigma^2)/2 = v + v^2 + c sigbar over F_2: returns (c, [v_1, v_2, ...]) or None.  c is unique if psi is not a polynomial."""
    N = len(s)
    r = [0] * (2 * N + 1)
    for i in range(1, N + 1):
        r[2 * i] += ZZ(s[i - 1]).binomial(2)
        for l in range(i + 1, N + 1): r[i + l] += s[i - 1] * s[l - 1]
    for c in (0, 1):
        w = [(r[m] + (c * s[m - 1] if 1 <= m <= N else 0)) % 2 for m in range(2 * N + 1)]
        v = [0] * (N + 1)
        # w = v + v^2, i.e. w_m = v_m + v_(m/2)
        full = [0] * (2 * N + 1)
        for m in range(1, 2 * N + 1):
            full[m] = (w[m] + (full[m // 2] if m % 2 == 0 else 0)) % 2
        if all(full[m] == 0 for m in range(N + 1, 2 * N + 1)):
            return c, full[1:N + 1]
    return None

def psi_is_polynomial(sb):
    S = {}
    for i, b in enumerate(sb, 1):
        if b: o = ZZ(i).odd_part(); S[o] = S.get(o, 0) + 1
    return all(c % 2 == 0 for c in S.values())

def analyse_C4a(rho, maxstates=10 ** 5):
    s = rho_sigma(rho)
    if s is None: return dict(applies=False, why='rho != (1+x)(1+2sigma) mod 8')
    sb = [c % 2 for c in s]
    while sb and sb[-1] == 0: sb.pop()
    if psi_is_polynomial(sb): return dict(applies=False, why='psi polynomial')
    dv = delta_split(s)
    if dv is None: return dict(applies=False, why='delta(sigma) not of the form v+v^2+c sigbar')
    c, v = dv
    N = max(len(s), 3); s = s + [0] * (N - len(s)); v = v + [0] * (N - len(v))
    cf = cf_of_C4(sb); mod = zz ** N
    a0 = cf.a(0)
    st = (Pz(0), Pz(1), 1, a0(0), 1, a0(1))              # q_(j-1), q_j, P_(j-1)(0), P_j(0), P_(j-1)(1), P_j(1)
    st = (st[0], st[1], F2(1), F2(a0(0)), F2(1), F2(a0(1)))
    seen = {}; Ds = []; j = 0
    while True:
        pos = j if j < cf.pre else cf.pre + (j - cf.pre) % cf.per
        if (pos, st) in seen: break
        seen[(pos, st)] = j
        qm, q, m0, p0, m1, p1 = st
        A = cf.a(j + 1)
        if A.degree() >= 2:
            Q = [ZZ(q[i]) for i in range(N)]
            sq = lambda k: sum(Q[i] * Q[k - i] for i in range(k + 1)) if k >= 0 else 0
            t = sum(s[i - 1] * (sq(i - 3) - sq(i - 2)) for i in range(1, N + 1)) + 3 * ZZ(p1) - ZZ(p0)
            t += 2 * sum(v[i - 1] * Q[i // 2 - 1] for i in range(2, N + 1))
            assert t % 2 == 0
            Ds.append((j, A.degree(), (t // 2) % 2))
        st = (q, (A * q + qm) % mod, p0, A(0) * p0 + m0, p1, A(1) * p1 + m1)
        j += 1
        assert j < maxstates
    degs = [cf.quot[i].degree() for i in range(1, cf.pre + cf.per)] + ([cf.quot[cf.pre].degree()] if cf.pre == 0 else [])
    ok = max(degs) <= 3 and all(D == 1 for _, _, D in Ds)
    return dict(applies=True, ok=ok, sigma=s, sb=sb, c=c, v=v, degs=degs, pre=cf.pre, per=cf.per, Ds=Ds, cf=cf, repeat=(seen[(pos, st)], j))

def analyse_C4b(rho):
    """kappa = kappa_0 + 2 tau, kappa_0 in {x^2, x+x^2+x^3}; R = y + y^3 + sum tau_i t_i(y), t_i = y S_(i-2), S_(-1) = 1, S_0 = 0, S_(k+1) = y (S_k + S_(k-1)).
    ok iff R = g + g^2 with g odd."""
    k = [ZZ(c) for c in ((Zx(list(rho)) - 1 - xx) // 2).list()]
    k += [0] * (4 - len(k))
    odd = [i for i, c in enumerate(k) if c % 2]
    if odd not in ([2], [1, 2, 3]): return dict(applies=False)
    tau = [((c - (1 if i in odd else 0)) // 2) % 2 for i, c in enumerate(k)]
    R = yy + yy ** 3; Sm, S = Py(1), Py(0)               # S_(i-2) for i = 1, 2
    for i in range(1, len(tau)):
        R += tau[i] * yy * Sm
        Sm, S = S, yy * (S + Sm)
    g = Py([R[m] if m % 2 else 0 for m in range(R.degree() + 1)])
    return dict(applies=True, ok=(R == g + g ** 2), tau=tau, R=R)

def law_C4(rho, nmax):
    """[v_2(H_n(f)), n = 1..nmax] predicted by C4a or C4b, or None."""
    b = analyse_C4b(rho)
    if b['applies']: return [n - 1 + (1 if n % 2 == 0 else 0) for n in range(1, nmax + 1)] if b['ok'] else None
    a = analyse_C4a(rho)
    if not (a['applies'] and a['ok']): return None
    S = {0}; s = 0; j = 1
    while s <= nmax: s += a['cf'].a(j).degree(); S.add(s); j += 1
    return [n - 1 + (0 if n - 1 in S else 1) for n in range(1, nmax + 1)]
