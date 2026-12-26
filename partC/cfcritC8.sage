# cfcritC8.sage -- Theorem C8 of Part C of the paper as an algorithm: rho = 1 + 2^t sigma (rho = 1 mod 2), f = (G-1)/x, partial quotients of degree 4, 5.
# Defines functions only.  Load after cfcrit.sage (it uses Pz, zz, cf_of, Dval of cfcrit.sage).  Section 12 of Part C of the paper.
#   psihat = [0; a_1, a_2, ...] over F_2[z] (as in Theorem C2), q_j, p_j, s_j = deg q_j, Q_j = 0/1 lift of q_j.
#   At a gap with d = deg a_(j+1) >= 4:  H_(s_j+2)(f)/2^(t(s_j+2)) = 4 (b_0 b_2 + b_1) mod 8, b_0 = D_j,
#   and for d = 5 also at s_j + 3.  Law of excess 2 (Theorem C8 (iii)):
#       v_2(H_n(f)) = t n + 0 (n = s_j), 1 (n = s_j + 1 or s_j + d - 1), 2 (s_j + 2 <= n <= s_j + d - 2)
#   iff  all deg a_j <= 5,  D_j = 1 at every gap,  b_1 + b_2 = 1 at every gap of degree 4 or 5.
#   b_2 = 1/2 <z^2 Q^2, sigma> + <z^2 q q^o, sigbar> + [t=1] <z^2 p^2, sigbar>                     (Lemma C8:b2)
#   b_1 = 1/2 <z Q^2, sigma> + <z q^2, E2> + <q, (E2 + taubar)^*> + [t>=2] (<z p^2, sigbar> + <q, (sigbar psi^2)^*>)   (Lemma C8:b1)
#   E2 = sum_(i<k) sigbar_i sigbar_k x^(i+k),  tau = (sigma - [sigbar])/2,  W^* = sum_k W(x^(2^k)).
# Decided here: (a) sigbar = x^m, m = 4, 5, every t: closed form (Proposition C8:closed);
#               (b) t = 1 and hypothesis (H): E2 + taubar = kappa sigbar + v + v^2, v in x F_2[x]: then <q, (E2+taubar)^*> = <q, v>,
#                   and the states (position, q_j, q_(j-1), p_j, p_(j-1) mod z^N) repeat (Proposition C8:finite).


def split_C8(rho):
    """(t, sigma) with rho = 1 + 2^t sigma, sigma = [sigma_1, ..., sigma_d] not 0 mod 2; None if rho != 1 mod 2."""
    c = [ZZ(a) for a in rho[1:]]
    if not any(c) or any(a % 2 for a in c):
        return None
    t = min(a.valuation(2) for a in c if a)
    return t, [a // 2 ** t for a in c]


def _sbar_tau(sigma):
    """sigbar, taubar as 0/1 lists indexed by the exponent (index 0 = 0)."""
    s = [0] + [ZZ(a) for a in sigma]
    sb = [a % 2 for a in s]
    tb = [((a - b) // 2) % 2 for a, b in zip(s, sb)]
    return sb, tb


def as_solve(w):
    """v (0/1 list, v[0] = 0) with v + v^2 = w over F_2, or None (w a 0/1 list with w[0] = 0)."""
    w = list(w); v = [0] * len(w)
    for n in range(len(w) - 1, 0, -1):
        if w[n]:
            if n % 2:
                return None
            m = n // 2
            v[m] ^^= 1; w[n] = 0; w[m] ^^= 1
    return v


def hyp_H(sigma):
    """(kappa, v) of hypothesis (H): E2 + taubar = kappa sigbar + v + v^2, or None."""
    sb, tb = _sbar_tau(sigma)
    L = 2 * len(sb)
    w = [0] * L
    for i in range(len(tb)):
        w[i] ^^= tb[i]
    for i in range(1, len(sb)):
        for k in range(i + 1, len(sb)):
            if sb[i] and sb[k]:
                w[i + k] ^^= 1
    for kappa in (0, 1):
        w2 = [w[i] ^^ (kappa * (sb[i] if i < len(sb) else 0)) for i in range(L)]
        v = as_solve(w2)
        if v is not None:
            return kappa, v
    return None


def closed_C8(t, sigma):
    """Proposition C8:closed.  None if sigbar is not x^4 or x^5; else (m, holds)."""
    sb, tb = _sbar_tau(sigma)
    supp = [i for i in range(len(sb)) if sb[i]]
    if len(supp) != 1 or supp[0] not in (4, 5):
        return None
    m = supp[0]; N = len(tb) - 1
    T = lambda n: tb[n] if 0 < n <= N else 0
    def Tstar(n):
        r = 0
        while n > 0:
            r ^^= T(n)
            if n % 2: break
            n //= 2
        return r
    Kmax = 7 * (N + 1) + 2           # enough: see the proof of Proposition C8:closed (the conditions are periodic beyond)
    ok = T(1) == 1 and all(T(2 * m * K + 1) == 0 for K in range(1, Kmax))
    ok = ok and (Tstar(2) ^^ T(3)) == 1
    ok = ok and all((Tstar(2 * m * K + 2) ^^ T(2 * m * K + 3)) == 0 for K in range(1, Kmax))
    return m, ok


def _pair(F, v, N):
    """<F, v> = sum_m F_m v_(m+1), F a polynomial (over ZZ or F_2), v a list indexed by the exponent, only m < N."""
    return sum(ZZ(F[m]) * ZZ(v[m + 1]) for m in range(min(F.degree() + 1, N)) if m + 1 < len(v))


def bvals(t, sigma, q, p, v, d):
    """(D_j, b_1, b_2) at a gap with d = deg a_(j+1) >= 2, from q, p (reduced modulo z^N), for t = 1 and (H) with polynomial v;
    formula (6.1) of Cmethods, Lemmas C8:b1, C8:b2.  b_1, b_2 are defined (and returned) only for d >= 4, else None."""
    D = Dval(t, sigma, tuple(int(q[i]) for i in range(len(sigma))), tuple(int(p[i]) for i in range(len(sigma))))
    if d < 4:
        return D, None, None
    s = [0] + [ZZ(a) for a in sigma]
    sb, tb = _sbar_tau(sigma)
    N = max(len(s), 2 * len(sb), len(v)) + 2
    E2 = [0] * (2 * len(sb))
    for i in range(1, len(sb)):
        for k in range(i + 1, len(sb)):
            if sb[i] and sb[k]:
                E2[i + k] ^^= 1
    Q = q.change_ring(ZZ); Q2 = (Q ** 2).truncate(N + 3)
    a1 = _pair(Q2.shift(1), s, N); a2 = _pair(Q2.shift(2), s, N)
    assert a1 % 2 == 0 and a2 % 2 == 0
    qo = q.parent()([c if i % 2 else 0 for i, c in enumerate(q)])
    b1 = a1 // 2 + _pair((q ** 2).shift(1), E2, N) + _pair(q, v, N)
    b2 = a2 // 2 + _pair((q * qo).shift(2), sb, N) + (t == 1) * _pair((p ** 2).shift(2), sb, N)
    return D, b1 % 2, b2 % 2


def analyse_C8(t, sigma, maxstates=10 ** 5):
    """dict(applies, ok, method, maxdeg) for Theorem C8; applies = False if the theorem does not decide (or max deg a_j <= 3: Theorem C2)."""
    sb, tb = _sbar_tau(sigma)
    try:
        cf = cf_of(sb[1:])
    except ValueError:
        return dict(applies=False, why='psi rational')
    maxdeg = max(cf.degs())
    if maxdeg <= 3:
        return dict(applies=False, why='max deg <= 3 (Theorem C2)', maxdeg=maxdeg)
    c = closed_C8(t, sigma)
    if c is not None:
        return dict(applies=True, ok=c[1], method='closed', maxdeg=maxdeg)
    if maxdeg > 5:
        return dict(applies=True, ok=False, method='deg >= 6', maxdeg=maxdeg)
    H = hyp_H(sigma) if t == 1 else None
    if H is None:
        return dict(applies=False, why='t >= 2' if t >= 2 else 'not (H)', maxdeg=maxdeg)
    kappa, v = H
    N = max(len(sigma) + 1, 2 * len(sb), len(v)) + 2
    q, qm, p, pm = Pz(1), Pz(0), Pz(0), Pz(1)
    seen = {}; j = 0; ok = True
    while True:
        pos = j if j < cf.pre else cf.pre + (j - cf.pre) % cf.per
        key = (pos, q, qm, p, pm)
        if key in seen:
            break
        seen[key] = j
        A = cf.a(j + 1); d = A.degree()
        if d >= 2:
            D, b1, b2 = bvals(t, sigma, q, p, v, d)
            ok = ok and D == 1 and (d < 4 or (b1 + b2) % 2 == 1)
        q, qm = (A * q + qm).truncate(N), q
        p, pm = (A * p + pm).truncate(N), p
        j += 1
        if j > maxstates:
            raise ValueError('too many states')
    return dict(applies=True, ok=ok, method='finite', maxdeg=maxdeg, states=(seen[key], j), kappa=kappa)


def predicted_law_C8(t, sigma, nmax):
    """[v_2(H_n(f)) for n = 1..nmax] when the law of Theorem C8 (iii) holds."""
    sb, tb = _sbar_tau(sigma)
    cf = cf_of(sb[1:])
    eps = {0: 0}; s = 0; j = 1
    while s <= nmax:
        d = cf.a(j).degree()
        for r in range(1, d):
            eps[s + r] = 1 if r in (1, d - 1) else 2
        s += d; eps[s] = 0; j += 1
    return [t * n + eps[n] for n in range(1, nmax + 1)]


def law_C8(rho, nmax):
    """[v_2(H_n(f)), n = 1..nmax] if Theorem C8 (Propositions C8:finite or C8:closed) proves the law of excess 2 for rho, else None."""
    ts = split_C8(rho)
    if ts is None:
        return None
    t, sigma = ts
    try:
        a = analyse_C8(t, sigma)
    except ValueError:
        return None
    if not (a['applies'] and a['ok']):
        return None
    return predicted_law_C8(t, sigma, nmax)
