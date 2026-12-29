# autoP5.sage -- the p-adic law at the gaps of the continued fraction of fbar, decided by a FINITE automaton modulo p^2; here p = b = 5.
# Adapted from ../partI/autoG.sage (b = 3), made generic in the prime PR = b.  Defines functions only.
#
#   Mod p = b: G(x^p) = G(x)^p, so G = rho G^p and rhobar Gbar^(p-1) = 1.  For p = 5: Gbar^4 = 1/rhobar.  Kind (a): rhobar = sigma^2, sigma(0) = 1, sigma not a
#   square: Gbar^2 = 1/sigma (Gbar(0) = 1 fixes the sign), Gbar is quadratic over F_p(x), and u = sum_m fbar_m z^(-m-1) (f = x^shift G; shift -1 means
#   f = (G - 1)/x) has an ultimately periodic continued fraction [0; a_1, a_2, ...] (a repeated state (P, Q) is an exact certificate).
#   p does not divide H_n iff n = s_j = deg q_j.  Gap lemma mod p^2: at a gap after s_j (d = deg a_(j+1) >= 2), v_p(H_(s+r)) >= min(r, d-r), and for
#   r in {1, d-1}: v_p = 1 iff Lambda_j = L_f(Q_j^2) != 0 mod p^2 (Q_j any lift of q_j of degree <= s_j + d - 2).
#   Automaton: period matrix M, M^k = alpha_k M + beta_k I; Frobenius alpha_(pk+e) = alpha_k(z^p) alpha_(p+e) + beta_k(z^p) alpha_e (e = 0..p-1);
#   transfer L_G(z^a S(z^p)) = sum_(i = a mod p) c_i L_G(z^((a-i)/p) S); state V_k = (L_G(z^t A_k^2), L_G(z^t A_k B_k), L_G(z^t B_k^2))_(t in W) mod p^2,
#   V_(pk+e) = M_e V_k; the orbit is computed in the observable quotient (Howell form over Z/p^2, numpy).
PR = 5
MODQ = PR * PR
_FP = GF(PR)
_Pz = PolynomialRing(_FP, 'z')
_Zz = PolynomialRing(ZZ, 'z')
ZQ = Integers(MODQ)


def rho_barp(rho):
    return _Pz([int(c) % PR for c in rho])


def sigma_of(rho):
    """sigma in F_p[z] with sigma^2 = rhobar, sigma(0) = 1 (kind (a) or (b)), or None (rhobar not a square: kind (c))."""
    rb = rho_barp(rho)
    if not rb.is_square():
        return None
    s = rb.sqrt()
    return s / s[0]


def kind(rho):
    """'a': rhobar = sigma^2, sigma not a square (Gbar quadratic); 'b': rhobar a 4th power (Gbar rational); 'c': rhobar not a square."""
    s = sigma_of(rho)
    if s is None:
        return 'c'
    return 'b' if s.is_square() else 'a'


def cf_polys(sigma, maxsteps=20000, shift=0):
    """Partial quotients a_1, a_2, ... (over F_p) of u = sum_m fbar_m z^(-m-1), f = x^shift Gbar, Gbar^2 = 1/sigma, as (pre, per): exact
    (a repeated state (P, Q) of the quadratic continued fraction).  None if Gbar is rational or no repetition is found."""
    R = sigma.parent()
    z = R.gen()
    d = sigma.degree()
    star = sigma.reverse()
    star = star / star.leading_coefficient()
    if star.is_square() or sigma.is_square():
        return None
    e = max(0, 2 * shift + 2 - d)
    D = z ** (d - 2 * shift - 2 + 2 * e) * star
    Q = z ** e * star
    P = R(0)
    h = D.degree() // 2
    S = PowerSeriesRing(R.base_ring(), 't', default_prec=h + 2)
    r = S(D.reverse()).add_bigoh(h + 1).sqrt()
    if r[0] != 1:
        r = -r
    fl = R([r[h - i] for i in range(h + 1)])
    seen, A = {}, []
    for step in range(maxsteps):
        a = (P + fl) // Q
        if step:
            if (P, Q) in seen:
                j = seen[(P, Q)]
                return A[:j], A[j:]
            seen[(P, Q)] = len(A)
            A.append(a)
        P = a * Q - P
        Q = (D - P ** 2) // Q
    return None


def cf_brute(fbar, n):
    """Check: the first partial quotients of u = sum fbar_m z^(-m-1) from a truncated series (fbar: list over F_p), by the Euclidean algorithm on
    (z^L, sum fbar_m z^(L-1-m)); returns the degrees of the partial quotients whose remainder is still determined."""
    L = len(fbar)
    a0 = _Pz({L: 1})
    b0 = _Pz({L - 1 - m: fbar[m] for m in range(L) if fbar[m]})
    degs = []
    while b0 and len(degs) < n:
        qq, rr = a0.quo_rem(b0)
        degs.append(qq.degree())
        a0, b0 = b0, rr
        if sum(degs) * 2 >= L - 2:
            break
    return degs


def _bal(v):
    v = int(v) % PR
    return v - PR if v > PR // 2 else v


def _lift(f):
    """Balanced lift of a polynomial over F_p (coefficients in [-(p-1)/2, (p-1)/2])."""
    return _Zz([_bal(c) for c in f.list()]) if f else _Zz(0)


def _convergents(A, J):
    q = {-1: _Pz(0), 0: _Pz(1)}
    p = {-1: _Pz(1), 0: _Pz(0)}
    for j in range(1, J + 1):
        q[j] = A[j - 1] * q[j - 1] + q[j - 2]
        p[j] = A[j - 1] * p[j - 1] + p[j - 2]
    return q, p


def _ab(tau, delta, k):
    a, b = _Pz(0), _Pz(1)
    for _ in range(k):
        a, b = tau * a + b, -delta * a
    return a, b


def _g_modq(rho, L):
    """g_m mod p^2, m < L (G = rho G(x^p))."""
    g = [0] * L
    g[0] = 1
    for m in range(1, L):
        t = 0
        for i in range(m % PR, min(len(rho) - 1, m) + 1, PR):
            if rho[i]:
                t += int(rho[i]) * g[(m - i) // PR]
        g[m] = t % MODQ
    return g


def analyse_P(rho, shift=-1, zero_at=None, maxstates=3000000):
    """Decide the law v_p(H_n(f)) = [n is a gap] (f = x^shift G; allowed zeros / excused gaps: zero_at) for rho of kind (a).
    'applies': kind (a) and every partial quotient of degree <= 3; 'ok': the law holds (True/False), None if undecided."""
    sg = sigma_of(rho)
    if sg is None or sg.degree() < 1 or sg.is_square():
        return dict(applies=False, why='rhobar not of kind (a)')
    cf = cf_polys(sg, shift=shift)
    if cf is None:
        return dict(applies=False, why='no periodic continued fraction found')
    pre, per = cf
    degs = [a.degree() for a in pre + per]
    info0 = dict(pre=[a.degree() for a in pre], per=[a.degree() for a in per])
    if max(degs) > 3:
        return dict(applies=False, why='a partial quotient of degree >= 4', **info0)
    if max(degs) == 1:
        return dict(applies=True, ok=True, states=0, why='no gap (method P)', zero_j=[], **info0)
    cq = [ZQ(c) for c in rho]
    r = len(rho) - 1
    l, j0 = len(per), len(pre)
    A = pre + per * 3
    J = j0 + 2 * l + 1
    q, p = _convergents(A, J)
    smax = q[J].degree()
    gq = [ZQ(x) for x in _g_modq(rho, 2 * smax + 10)]
    fq = [gq[m - shift] if m - shift >= 0 else ZQ(0) for m in range(2 * smax + 9)]
    zj = set()
    for m in ([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or [])):
        zj.add(next(j for j in range(J) if q[j].degree() < m < q[j + 1].degree()))
    for j in zj:
        if A[j].degree() != 2:
            return dict(applies=True, ok=False, why='the allowed zero is in a gap of length >= 2', **info0)

    def Lam_direct(F):
        return sum(ZQ(F[m]) * fq[m] for m in range(F.degree() + 1)) if F else ZQ(0)
    bad = [j for j in range(0, j0 + l) if A[j].degree() >= 2 and j not in zj and Lam_direct(_lift(q[j]) ** 2) == 0]
    if bad:
        return dict(applies=True, ok=False, bad=bad, **info0)
    classes = [c for c in range(j0, j0 + l) if A[c].degree() >= 2]
    if not classes:
        return dict(applies=True, ok=True, states=0, zero_j=sorted(zj), **info0)
    M = identity_matrix(_Pz, 2)
    for i in range(j0, j0 + l):
        M = M * matrix(_Pz, [[A[i], 1], [1, 0]])
    tau, delta = M.trace(), M.det()
    ae = [_ab(tau, delta, e) for e in range(2 * PR)]       # M^0 .. M^(2p-1)
    Y = []
    for e in range(PR):
        aP, bP = [_lift(x) for x in ae[PR + e]]
        a0, b0 = [_lift(x) for x in ae[e]]
        Y.append((aP, a0, bP, b0))
    Xs = []
    for c in classes:
        Q1, Q0 = _lift(q[c + l]), _lift(q[c])
        Xs.append((Q1 * Q1, 2 * Q1 * Q0, Q0 * Q0))
    degY = max(max((y * yy).degree() for y in Yt for yy in Yt if y and yy) for Yt in Y)
    degX = max(x.degree() for X in Xs for x in X if x)
    tlo = min(-(r // (PR - 1)) - 2, -shift - 1)
    thi = max((degY + 1) // (PR - 1), degX - shift) + 1
    W = list(range(tlo, thi + 1))
    nW = len(W)
    idx = {t: i for i, t in enumerate(W)}

    def lamshift(Yp, t):
        w = [ZQ(0)] * nW
        for a0_, ya in enumerate(Yp.list()):
            if ya % MODQ == 0:
                continue
            a = t + a0_
            for i in range(r + 1):
                if (a - i) % PR == 0 and cq[i] != 0:
                    tp = (a - i) // PR
                    assert tlo <= tp <= thi, 'window too small'
                    w[idx[tp]] += ZQ(ya) * cq[i]
        return w
    Ms = []
    for e in range(PR):
        aP, a0, bP, b0 = Y[e]
        comb = [((aP * aP), 2 * aP * a0, (a0 * a0)),
                ((aP * bP), (aP * b0 + a0 * bP), (a0 * b0)),
                ((bP * bP), 2 * bP * b0, (b0 * b0))]
        Mx = matrix(ZQ, 3 * nW, 3 * nW)
        for sp in range(3):
            for t in W:
                row = sp * nW + idx[t]
                for s in range(3):
                    if comb[sp][s]:
                        w = lamshift(comb[sp][s], t)
                        for k2 in range(nW):
                            if w[k2]:
                                Mx[row, s * nW + k2] += w[k2]
        Ms.append(Mx)
    V0 = vector(ZQ, [0] * (2 * nW) + [gq[t] if t >= 0 else 0 for t in W])
    funcs = []
    for X in Xs:
        f = vector(ZQ, 3 * nW)
        for s in range(3):
            for t0, xc in enumerate(X[s].list()):
                if xc % MODQ:
                    f[s * nW + idx[t0 - shift]] += ZQ(xc)       # L_f(z^t0 S) = L_G(z^(t0 - shift) S)
        funcs.append(f)
    return _howell_orbit(Ms, funcs, V0, classes, zj, maxstates, dict(zero_j=sorted(zj), **info0))


class _HowellQ:
    """A submodule of (Z/p^2)^N: rows with distinct pivots (first nonzero entry 1 or p), Howell-closed (p r is in the span when r has pivot p),
    so that 'reduces to 0' is the membership test."""
    def __init__(self, N):
        self.piv = {}
        self.added = []

    def reduce(self, v, track=False):
        import numpy as np
        v = v % MODQ
        coef = {}
        while True:
            nz = np.flatnonzero(v)
            if len(nz) == 0:
                return v, coef, None
            c = int(nz[0])
            row = self.piv.get(c)
            if row is None:
                return v, coef, c
            if row[c] == 1:
                k = int(v[c])
            elif v[c] % PR == 0:
                k = int(v[c]) // PR
            else:
                return v, coef, c
            v = (v - k * row) % MODQ
            if track:
                coef[c] = (coef.get(c, 0) + k) % MODQ

    def insert(self, v):
        stack = [v]
        while stack:
            w, _, c = self.reduce(stack.pop())
            if c is None:
                continue
            a = int(w[c])
            if a % PR:
                w = (w * pow(a, -1, MODQ)) % MODQ
            else:
                w = (w * pow(a // PR, -1, MODQ)) % MODQ     # a = p u, u a unit mod p: pivot p
            old = self.piv.get(c)
            self.piv[c] = w
            self.added.append(w)
            if w[c] == PR:
                stack.append((PR * w) % MODQ)
            if old is not None:
                stack.append(old)


def _howell_orbit(Ms, funcs, V0, classes, zj, maxstates, info):
    """Observable quotient (module O generated by the phi_c M_w, Howell basis h_1..h_D), states y = (h_i . V_k) mod p^2, y_(pk+e) = T_e y_k;
    orbit of y_0: k = 0 for the classes not in zj, and all k >= 1 (words with a nonzero leading digit)."""
    import numpy as np
    A = [np.array(Mx.change_ring(ZZ), dtype=np.int64) for Mx in Ms]
    N = A[0].shape[0]
    Hw = _HowellQ(N)
    for f in funcs:
        Hw.insert(np.array(f.change_ring(ZZ), dtype=np.int64))
    done = 0
    while done < len(Hw.added):
        h = Hw.added[done]
        done += 1
        for e in range(PR):
            Hw.insert(h.dot(A[e]) % MODQ)
    cols = sorted(Hw.piv)
    R = np.array([Hw.piv[c] for c in cols], dtype=np.int64)
    pos = {c: i for i, c in enumerate(cols)}
    D = len(cols)

    def express(v):
        w, coef, c = Hw.reduce(v, track=True)
        assert c is None, 'module not closed'
        x = np.zeros(D, dtype=np.int64)
        for cc, k in coef.items():
            x[pos[cc]] = k
        return x
    T = [np.array([express(R[i].dot(A[e]) % MODQ) for i in range(D)], dtype=np.int64) for e in range(PR)]
    Fm = np.array([express(np.array(f.change_ring(ZZ), dtype=np.int64)) for f in funcs], dtype=np.int64)
    y0 = R.dot(np.array(V0.change_ring(ZZ), dtype=np.int64)) % MODQ
    info = dict(info, dim=D, N=N)
    out0 = Fm.dot(y0) % MODQ
    for i, c in enumerate(classes):
        if c not in zj and out0[i] == 0:
            return dict(applies=True, ok=False, states=1, bad_class=c, **info)
    seen = set()
    todo = []
    for e in range(1, PR):
        w = T[e].dot(y0) % MODQ
        if w.tobytes() not in seen:
            seen.add(w.tobytes())
            todo.append(w)
    while todo:
        X = np.array(todo)
        if (Fm.dot(X.T) % MODQ == 0).any():
            return dict(applies=True, ok=False, states=len(seen), **info)
        new = []
        for e in range(PR):
            for w in X.dot(T[e].T) % MODQ:
                key = w.tobytes()
                if key not in seen:
                    seen.add(key)
                    new.append(w)
        if len(seen) > maxstates:
            return dict(applies=True, ok=None, why='too many states', states=len(seen), **info)
        todo = new
    return dict(applies=True, ok=True, states=len(seen), **info)


def predicted_v(an, N, zero_at=None):
    """[v_p(H_n), n = 1..N] under the law (an['ok'] True): 0 at the s_j, 1 at the gaps; None at the allowed zeros / excused n."""
    pre, per = an['pre'], an['per']
    S, n, i = {0}, 0, 0
    while n <= N:
        n += pre[i] if i < len(pre) else per[(i - len(pre)) % len(per)]
        S.add(n)
        i += 1
    Z = set([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or []))
    return [None if n in Z else 0 if n in S else 1 for n in range(1, N + 1)]
