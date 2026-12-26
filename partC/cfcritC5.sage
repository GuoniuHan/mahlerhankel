# cfcritC5.sage -- Theorem C5 of Part C of the paper as an algorithm: rho = 1 + 2^t sigma, sigma = x + x^2 mod 2, f = (G-1)/x.  Defines functions only.
# Notation:  sigma = x - x^2 + 2 tau;  Theta (mod 4), theta = Theta mod 2;  delta + delta^2 = theta (delta mod 2 is called lambda in the text);
#   y = z^2 delta + delta_1 z + delta_2 = [0; a_1, a_2, ...] over F_2[z], convergents p_j/q_j, s_j = deg q_j;
#   v_2(H_n(f)) = (t+1) n - 1 + v_2(H_(n-1)(Phi)),  H_m(Phi) odd iff m = s_j,  H_(s_j+1)(Phi) = 2 D_j mod 4 at a gap.
F2 = GF(2)
Pz = PolynomialRing(F2, 'z'); zz = Pz.gen()
Fz = Pz.fraction_field()
LW = LaurentSeriesRing(F2, 'w', default_prec=600); ww = LW.gen()

def _to_w5(f):
    f = Fz(f); n, d = f.numerator(), f.denominator()
    nw = sum((ww ** (-i) for i in n.exponents()), LW(0))
    dw = sum((ww ** (-i) for i in d.exponents()), LW(0))
    return nw / dw

def split_C5(rho):
    """(t, sigma) if rho = 1 + 2^t sigma with sigma = x + x^2 mod 2, else None.  sigma[i] = sigma_i, sigma[0] = 0."""
    c = [ZZ(a) for a in rho[1:]]
    if not any(c) or any(a % 2 for a in c): return None
    t = min(a.valuation(2) for a in c if a)
    s = [0] + [a // 2 ** t for a in c]
    if [i for i in range(len(s)) if s[i] % 2] != [1, 2]: return None
    return t, s

def Theta_C5(t, s):
    """Theta mod 4, as a list indexed by the exponent."""
    N = len(s) + 6
    s = list(s) + [0] * (N - len(s))
    tau = [0] * N
    for i in range(1, N):
        tau[i] = (s[i] - (i == 1) + (i == 2)) // 2
    Th = list(tau)
    if t == 1:
        Th[3] += 1; Th[4] -= 1
        for i in range(2, N): Th[i] += 2 * tau[i - 2]
    elif t == 2:
        Th[3] += 2; Th[4] += 2
    return [a % 4 for a in Th]

class CFy:
    """Continued fraction of y = z^2 delta + delta_1 z + delta_2, exact in F_2(z)(delta), delta^2 + delta = theta(1/z)."""
    def __init__(self, th, maxsteps=2000):
        d = len(th) - 1
        self.c = Fz(sum((zz ** (d - i) for i in range(1, d + 1) if th[i]), Pz(0))) / zz ** d
        M = 560; dw = LW(0)
        for i in range(1, d + 1):
            if th[i]:
                e = i
                while e < M: dw += ww ** e; e *= 2
        dw = dw.add_bigoh(M)
        a, b = Fz((th[1] % 2) * zz + (th[1] + th[2]) % 2), Fz(zz ** 2)
        seen = {}; self.quot = []
        for j in range(maxsteps):
            if (a, b) in seen:
                self.pre, self.per = seen[(a, b)], j - seen[(a, b)]; return
            seen[(a, b)] = j
            e = _to_w5(a) + _to_w5(b) * dw
            assert e.prec() > 20
            fl = sum((zz ** (-ex) for ex in e.exponents() if ex <= 0), Pz(0))
            self.quot.append(fl)
            a = a - Fz(fl)
            nrm = a * a + a * b + b * b * self.c
            if nrm == 0: raise ValueError('rational')
            a, b = (a + b) / nrm, b / nrm
        raise ValueError('no period found')
    def a(self, j):
        return self.quot[j] if j < self.pre + self.per else self.quot[self.pre + (j - self.pre) % self.per]

_CF5 = {}
def cf_of_C5(th):
    th = [ZZ(a) % 2 for a in th]
    while len(th) > 3 and th[-1] == 0: th.pop()
    if is_poly_AS(th): raise ValueError('rational')
    k = tuple(th)
    if k not in _CF5: _CF5[k] = CFy(k)
    return _CF5[k]

def is_poly_AS(th):
    """theta = v + v^2 with v a polynomial?  iff for every odd m, sum_k theta_(m 2^k) = 0."""
    d = len(th) - 1
    return all(sum(th[m * 2 ** k] for k in range(20) if m * 2 ** k <= d) % 2 == 0 for m in range(1, d + 1, 2))

def Dval_C5(t, Th, q, p):
    """formula (C5:D) of Part C of the paper; q, p polynomials over F_2 (exact or reduced modulo z^N, N >= deg Theta)."""
    N = len(Th)
    th = [a % 2 for a in Th]
    q0 = [int(q[i]) for i in range(N)]
    A = B = 0
    for m in range(3, N):
        e = m - 3
        if Th[m]:
            A += Th[m] * sum(q0[i] * q0[e - i] for i in range(e + 1))
            B += th[m] * sum(q0[i] * q0[e - i] for i in range(0, e + 1) if (e - i) % 2 == 0)
    A %= 4
    assert A % 2 == 0, 'A odd'
    d1, d2 = th[1], (th[1] + th[2]) % 2
    v = A // 2 + B + int(p[0]) + d2 * q0[0]
    if t == 1: v += int(p[1]) + d2 * q0[1] + d1 * q0[0]
    return v % 2

def analyse_C5(t, s):
    Th = Theta_C5(t, s); cf = cf_of_C5(Th)
    N = max(2, max(i for i in range(len(Th)) if Th[i]))        # deg Theta (coefficients mod 4), as in Theorem C5 (iv)
    q, qm, p, pm = Pz(1), Pz(0), Pz(0), Pz(1)
    seen = {}; Ds = []; j = 0
    while True:
        pos = j if j < cf.pre else cf.pre + (j - cf.pre) % cf.per
        key = (pos, q, qm, p, pm)
        if key in seen: break
        seen[key] = j
        A = cf.a(j + 1)
        if A.degree() >= 2: Ds.append((j, A.degree(), Dval_C5(t, Th, q, p)))
        q, qm = (A * q + qm).truncate(N), q
        p, pm = (A * p + pm).truncate(N), p
        j += 1
    maxd = max(cf.a(i).degree() for i in range(1, cf.pre + cf.per))
    return dict(ok=maxd <= 3 and all(D for _, _, D in Ds), maxdeg=maxd, Ds=Ds, cf=cf, j1=seen[key], j2=j, Th=Th)

def closed_C5(t, s):
    """closed_C5 form (the proposition "closed form" of Part C of the paper): (m, holds) if sigma is in the class kappa = x^m, m = 1, 2, 3; else None."""
    L = max(len(s), 7) + 2; s = list(s) + [0] * (L - len(s))
    u = s[1] + s[2]
    for m in (1, 2, 3):
        if all((s[i] - 2 * (i == m + 2) - u * (i == 4) - 2 * (t == 1) * (i in (3, 4))) % 4 == 0 for i in range(3, L)):
            if m == 1:
                ok = (s[5] - 2 * u * (t == 1)) % 8 == 0 and all(s[i] % 8 == 0 for i in range(11, L, 6))
            else:
                ct = {1: 2, 2: 0}.get(t, 4)
                ok = (s[3] - ct - 2 * u) % 8 == 0 and all(s[i] % 8 == 0 for i in range(2 * m + 7, L, 2 * m + 4)) \
                     and all(s[i] % 8 == 0 for i in range(2 * m + 3, L, 2 * m + 4))
            return m, ok
    return None

def law_C5(rho, nmax):
    """[v_2(H_n(f)), n = 1..nmax] given by Theorem C5, or None if it does not apply or the law of excess <= 1 fails."""
    ts = split_C5(rho)
    if ts is None: return None
    t, s = ts
    if is_poly_AS([a % 2 for a in Theta_C5(t, s)]): return None          # theta = v + v^2
    an = analyse_C5(t, s)
    if not an['ok']: return None
    S = {0}; x = 0; j = 1
    while x < nmax: x += an['cf'].a(j).degree(); S.add(x); j += 1
    return [(t + 1) * n - 1 + (0 if n - 1 in S else 1) for n in range(1, nmax + 1)]
