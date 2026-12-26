# autoG.sage (copied from ../partG/autoG.sage, then: orbit by a Howell form over Z/9, _howell_orbit) -- Method G4/G5 for b = 3, f = x^s G: the 3-adic law at the gaps of the continued fraction of Gbar, decided by a FINITE automaton.
# Defines functions only.  Needs cf3.sage (rho_bar3).
#   u = sum_m gbar_m z^(-m-1) = [0; a_1, a_2, ...] over F_3 (Gbar = rhobar^(-1/2)), convergents p_j/q_j, s_j = deg q_j, d_(j+1) = deg a_(j+1).
#   Gap lemma (mod 9): v_3(H_n) = 0 iff n = s_j; at a gap after s_j (d = d_(j+1) >= 2): v_3(H_(s+r)) >= 2 for 2 <= r <= d-2 and,
#   for r in {1, d-1}, v_3(H_(s+r)) = 1 iff Lambda_j = Lam(Q_j^2) != 0 mod 9, Lam(F) = sum_m F_m g_m, Q_j any lift of q_j of degree <= s_j.
#   Automaton: periodic part, period matrix M (trace tau, det delta), M^k = alpha_k M + beta_k I, q_(c+lk) = alpha_k q_(c+l) + beta_k q_c;
#   alpha_(3k+e) = alpha_k(z^3) a_(3+e) + beta_k(z^3) a_e (char 3); transfer Lam(z^a S(z^3)) = sum_(i = a mod 3) c_i Lam(z^((a-i)/3) S) (G = rho G(x^3)).
#   State V_k = (Lam(z^t A_k^2), Lam(z^t A_k B_k), Lam(z^t B_k^2))_(t in W) mod 9, V_(3k+e) = M_e V_k: the orbit of V_0 is finite.
F3 = GF(3)
_Pz = PolynomialRing(F3, 'z')
_Zz = PolynomialRing(ZZ, 'z')
_z = _Pz.gen()
Z9 = Integers(9)


def cf_polys(sigma, maxsteps=5000, shift=0):
    """Partial quotients a_1, a_2, ... (polynomials over F_3) of u = sum_m gbar_m z^(-m-1), Gbar^2 = 1/sigma, as (pre, per): exact
    (a repeated state (P, Q) of the quadratic continued fraction).  None if Gbar is rational."""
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


def _lift(f):
    """Balanced lift of a polynomial over F_3 (coefficients -1, 0, 1)."""
    return _Zz([(lambda v: v - 3 if v == 2 else v)(int(c)) for c in f.list()]) if f else _Zz(0)


def _convergents(A, J):
    """q_j, p_j (j = -1..J) from the partial quotients A[0] = a_1, ... (u = [0; a_1, ...])."""
    q = {-1: _Pz(0), 0: _Pz(1)}
    p = {-1: _Pz(1), 0: _Pz(0)}
    for j in range(1, J + 1):
        q[j] = A[j - 1] * q[j - 1] + q[j - 2]
        p[j] = A[j - 1] * p[j - 1] + p[j - 2]
    return q, p


def _ab(tau, delta, k):
    """(alpha_k, beta_k) with M^k = alpha_k M + beta_k I, M^2 = tau M - delta I."""
    a, b = _Pz(0), _Pz(1)
    for _ in range(k):
        a, b = tau * a + b, -delta * a
    return a, b


def analyse_G(rho, check=True, shift=0, zero_at=None, bfs='howell', maxstates=3000000):
    """Decide the law v_3(H_n(G)) = [n is a gap] (n >= 1) for rho (integers).  Returns a dict with 'applies' (CF periodic, every
    partial quotient of degree <= 3), 'ok' (the law holds: every Lambda_j != 0 mod 9), the period data and the number of automaton states."""
    sb = rho_bar3(rho)
    if sb.degree() < 1:
        return dict(applies=False, why='rho = 1 mod 3')
    cf = cf_polys(sb, shift=shift)
    if cf is None:
        return dict(applies=False, why='Gbar rational (rhobar a square)')
    pre, per = cf
    degs = [a.degree() for a in pre + per]
    if max(degs) > 3:
        return dict(applies=False, why='a partial quotient of degree >= 4', degs=(pre, per))
    if max(degs) == 1:
        return dict(applies=True, ok=True, states=0, pre=[1] * len(pre), per=[1] * len(per), why='no gap (method P)', zero_j=None)
    c9 = [Z9(c) for c in rho]
    r = len(rho) - 1
    l, j0 = len(per), len(pre)                       # a_(j+1) periodic for j >= j0, i.e. a_(j0+1), ..., a_(j0+l) is one period
    A = pre + per * 3
    J = j0 + 2 * l + 1
    q, p = _convergents(A, J)
    smax = q[J].degree()
    g9 = [Z9(x) for x in _g_mod9(rho, 2 * smax + 10)]
    f9 = [g9[m - shift] if m - shift >= 0 else Z9(0) for m in range(2 * smax + 9)]      # f = x^shift G (shift -1: (G-1)/x)
    zj = set()                                         # the gaps containing an allowed zero: their first occurrence is not tested
    for m in ([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or [])):
        zj.add(next(j for j in range(J) if q[j].degree() < m < q[j + 1].degree()))
    for j in zj:                                       # a zero inside a gap of length >= 2: the other end has the same Lambda_j = 0 mod 9
        if A[j].degree() != 2:
            return dict(applies=True, ok=False, why='the allowed zero is in a gap of length >= 2', pre=[a.degree() for a in pre], per=[a.degree() for a in per])

    def Lam_direct(F):
        return sum(Z9(F[m]) * f9[m] for m in range(F.degree() + 1)) if F else Z9(0)
    # gaps of the pre-period (and the first period, as a check): direct
    bad = []
    for j in range(0, j0 + l):
        if A[j].degree() >= 2 and j not in zj:
            Q = _lift(q[j])
            if Lam_direct(Q * Q) == 0:
                bad.append(j)
    if bad:
        return dict(applies=True, ok=False, bad=bad, pre=[a.degree() for a in pre], per=[a.degree() for a in per])
    # period matrix from the convergent c = j0: (q_(c+1), q_c) M = ...; use (q_(c+l), q_(c+l-1)) = (q_c, q_(c-1)) M
    M = identity_matrix(_Pz, 2)
    for i in range(j0, j0 + l):
        M = M * matrix(_Pz, [[A[i], 1], [1, 0]])
    tau, delta = M.trace(), M.det()
    ae = [_ab(tau, delta, e) for e in range(6)]          # (alpha, beta) of M^0 .. M^5
    # A_(3k+e) = A_k(z^3) a(3+e) + B_k(z^3) a(e),  B_(3k+e) = A_k(z^3) b(3+e) + B_k(z^3) b(e)
    Y = []
    for e in range(3):
        a3, b3 = [_lift(x) for x in ae[3 + e]]
        a0, b0 = [_lift(x) for x in ae[e]]
        Y.append((a3, a0, b3, b0))
    # functionals: for each gap class c in [j0, j0+l) with deg a_(c+1) >= 2: Lambda_(c+lk) = Lam((A_k Q1 + B_k Q0)^2), Q1 = lift q_(c+l), Q0 = lift q_c
    classes = [c for c in range(j0, j0 + l) if A[c].degree() >= 2]
    if not classes:                                    # no gap in the periodic part: the pre-period was checked directly
        return dict(applies=True, ok=True, states=0, pre=[a.degree() for a in pre], per=[a.degree() for a in per], zero_j=sorted(zj))
    Xs = []
    for c in classes:
        Q1, Q0 = _lift(q[c + l]), _lift(q[c])
        Xs.append((Q1 * Q1, 2 * Q1 * Q0, Q0 * Q0))
    degY = max(max((y * yy).degree() for y in Yt for yy in Yt if y and yy) for Yt in Y)
    degX = max(x.degree() for X in Xs for x in X if x)
    tlo, thi = min(-(r // 2) - 2, -shift - 1), max((degY + 1) // 2, degX - shift) + 1
    W = list(range(tlo, thi + 1))
    nW = len(W)
    idx = {t: i for i, t in enumerate(W)}
    # transfer matrix pieces: T[S'][S] as nW x nW over Z/9 for each e
    def lamshift(Yp, t):
        """Coefficient vector over W: Lam(z^t Yp S(z^3)) = sum_t' w_t' Lam(z^t' S)."""
        w = [Z9(0)] * nW
        for a0, ya in enumerate(Yp.list()):
            if ya % 9 == 0:
                continue
            a = t + a0
            for i in range(r + 1):
                if (a - i) % 3 == 0 and c9[i] != 0:
                    tp = (a - i) // 3
                    assert tlo <= tp <= thi, 'window too small'      # tlo <= -r/2 and thi >= deg/2: never fails
                    w[idx[tp]] += Z9(ya) * c9[i]
        return w
    Ms = []
    for e in range(3):
        a3, a0, b3, b0 = Y[e]
        # S' in (A'^2, A'B', B'^2) as combinations of S(z^3) in (A^2, AB, B^2) times polynomials
        comb = [((a3 * a3), 2 * a3 * a0, (a0 * a0)),
                ((a3 * b3), (a3 * b0 + a0 * b3), (a0 * b0)),
                ((b3 * b3), 2 * b3 * b0, (b0 * b0))]
        Mx = matrix(Z9, 3 * nW, 3 * nW)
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
    # V_0: A_0 = 0, B_0 = 1
    V0 = vector(Z9, [0] * (2 * nW) + [g9[t] if t >= 0 else 0 for t in W])
    funcs = []
    for X in Xs:
        f = vector(Z9, 3 * nW)
        for s in range(3):
            for t0, xc in enumerate(X[s].list()):
                if xc % 9:
                    f[s * nW + idx[t0 - shift]] += Z9(xc)          # L_f(z^t0 S) = L_G(z^(t0 - shift) S)
        funcs.append(f)
    if bfs == 'howell':                                # observable quotient by a Howell form over Z/9 (numpy), then the orbit
        return _howell_orbit(Ms, funcs, V0, classes, zj, maxstates,
                             dict(pre=[a.degree() for a in pre], per=[a.degree() for a in per], zero_j=sorted(zj)))
    if bfs:                                            # the orbit of V_0 itself (no minimization): Theorem (iv) as stated
        return _bfs_orbit(Ms, funcs, V0, classes, zj, maxstates,
                          dict(pre=[a.degree() for a in pre], per=[a.degree() for a in per], zero_j=sorted(zj)))
    red = minimize_observable([Mx.change_ring(ZZ) for Mx in Ms], [f.change_ring(ZZ) for f in funcs])
    H, Ts, Fs = red
    y0 = tuple(int(sum(int(H[i][k]) * int(V0[k]) for k in range(len(V0)) if H[i][k])) % 9 for i in range(len(H)))
    def ap(T, y):
        return tuple(sum(T[i][k] * y[k] for k in range(len(y)) if T[i][k]) % 9 for i in range(len(y)))
    for F, c in zip(Fs, classes):                      # k = 0 (the convergent c itself), unless it is the gap of the allowed zero
        if c not in zj and sum(a * b for a, b in zip(F, y0)) % 9 == 0:
            return dict(applies=True, ok=False, states=1, bad_class=c, pre=[a.degree() for a in pre], per=[a.degree() for a in per])
    start = [ap(Ts[1], y0), ap(Ts[2], y0)]             # k >= 1: the words with a nonzero leading digit
    seen = set(start)
    todo = list(start)
    while todo:
        y = todo.pop()
        for F, c in zip(Fs, classes):
            if sum(a * b for a, b in zip(F, y)) % 9 == 0:
                return dict(applies=True, ok=False, states=len(seen), bad_class=c, pre=[a.degree() for a in pre], per=[a.degree() for a in per])
        for T in Ts:
            y2 = ap(T, y)
            if y2 not in seen:
                seen.add(y2)
                todo.append(y2)
                if len(seen) > 2000000:
                    return dict(applies=True, ok=None, why='too many states')
    return dict(applies=True, ok=True, states=len(seen), dim=len(H), pre=[a.degree() for a in pre], per=[a.degree() for a in per], zero_j=sorted(zj))


def _bfs_orbit(Ms, funcs, V0, classes, zj, maxstates, info):
    """Orbit of V_0 under V_(3k+e) = M_e V_k (numpy, modulo 9): every V_k, k >= 1 (words with a nonzero leading digit), and V_0
    for the classes c not in zj; ok = False as soon as a functional phi_c vanishes."""
    import numpy as np
    A = [np.array(Mx.change_ring(ZZ), dtype=np.int64) for Mx in Ms]
    Fm = np.array([f.change_ring(ZZ) for f in funcs], dtype=np.int64)          # rows = phi_c
    v0 = np.array(V0.change_ring(ZZ), dtype=np.int64)
    out0 = Fm.dot(v0) % 9
    for i, c in enumerate(classes):
        if c not in zj and out0[i] == 0:
            return dict(applies=True, ok=False, states=1, bad_class=c, k=0, **info)
    seen = set()
    todo = []
    for e in (1, 2):
        w = A[e].dot(v0) % 9
        key = w.tobytes()
        if key not in seen:
            seen.add(key)
            todo.append(w)
    while todo:
        new = []
        X = np.array(todo)                                  # batch: rows = states
        if (Fm.dot(X.T) % 9 == 0).any():
            return dict(applies=True, ok=False, states=len(seen), **info)
        for e in range(3):
            Y = X.dot(A[e].T) % 9
            for w in Y:
                key = w.tobytes()
                if key not in seen:
                    seen.add(key)
                    new.append(w)
        if len(seen) > maxstates:
            return dict(applies=True, ok=None, why='too many states', states=len(seen), **info)
        todo = new
    return dict(applies=True, ok=True, states=len(seen), dim=len(v0), **info)


class _Howell9:
    """A submodule of (Z/9)^N: rows with distinct pivots (first nonzero entry 1 or 3), closed in the sense of Howell
    (3 r is in the span of the later rows when r has pivot 3), so that 'reduces to 0' is the membership test."""
    def __init__(self, N):
        import numpy as np
        self.np = np
        self.N = N
        self.piv = {}
        self.added = []                       # every row ever put in (they generate the module)

    def reduce(self, v, track=False):
        np = self.np
        v = v % 9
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
            elif v[c] % 3 == 0:
                k = int(v[c]) // 3
            else:
                return v, coef, c
            v = (v - k * row) % 9
            if track:
                coef[c] = (coef.get(c, 0) + k) % 9

    def insert(self, v):
        stack = [v]
        while stack:
            w, _, c = self.reduce(stack.pop())
            if c is None:
                continue
            a = int(w[c])
            if a % 3:
                w = (w * pow(a, -1, 9)) % 9
            else:
                w = (w * (a // 3)) % 9          # a = 3 or 6: times 1 or 2 (a unit), pivot 3
            old = self.piv.get(c)
            self.piv[c] = w
            self.added.append(w)
            if w[c] == 3:
                stack.append((3 * w) % 9)
            if old is not None:
                stack.append(old)


def _howell_orbit(Ms, funcs, V0, classes, zj, maxstates, info):
    """The observable quotient (module O generated by the phi_c M_w, a Howell basis h_1..h_D), the states y = (h_i . V_k) mod 9,
    y_(3k+e) = T_e y_k; then the orbit as in _bfs_orbit."""
    import numpy as np
    A = [np.array(Mx.change_ring(ZZ), dtype=np.int64) for Mx in Ms]
    N = A[0].shape[0]
    Hw = _Howell9(N)
    done = 0
    for f in funcs:
        Hw.insert(np.array(f.change_ring(ZZ), dtype=np.int64))
    while done < len(Hw.added):
        h = Hw.added[done]
        done += 1
        for e in range(3):
            Hw.insert(h.dot(A[e]) % 9)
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
    T = [np.array([express(R[i].dot(A[e]) % 9) for i in range(D)], dtype=np.int64) for e in range(3)]   # h_i M_e = sum_k T[i,k] h_k
    Fm = np.array([express(np.array(f.change_ring(ZZ), dtype=np.int64)) for f in funcs], dtype=np.int64)
    y0 = R.dot(np.array(V0.change_ring(ZZ), dtype=np.int64)) % 9
    info = dict(info, dim=D, N=N)
    out0 = Fm.dot(y0) % 9
    for i, c in enumerate(classes):
        if c not in zj and out0[i] == 0:
            return dict(applies=True, ok=False, states=1, bad_class=c, **info)
    seen = set()
    todo = []
    for e in (1, 2):
        w = T[e].dot(y0) % 9
        if w.tobytes() not in seen:
            seen.add(w.tobytes())
            todo.append(w)
    while todo:
        X = np.array(todo)
        if (Fm.dot(X.T) % 9 == 0).any():
            return dict(applies=True, ok=False, states=len(seen), **info)
        new = []
        for e in range(3):
            for w in X.dot(T[e].T) % 9:
                key = w.tobytes()
                if key not in seen:
                    seen.add(key)
                    new.append(w)
        if len(seen) > maxstates:
            return dict(applies=True, ok=None, why='too many states', states=len(seen), **info)
        todo = new
    return dict(applies=True, ok=True, states=len(seen), **info)


def _g_mod9(rho, L):
    g = [0] * L
    g[0] = 1
    for m in range(1, L):
        t = 0
        for i in range(m % 3, min(len(rho) - 1, m) + 1, 3):
            if rho[i]:
                t += rho[i] * g[(m - i) // 3]
        g[m] = t % 9
    return g


def predicted_v3(an, N, zero_at=None):
    """[v_3(H_n), n = 1..N] under the law (an['ok'] True): 0 at the s_j, 1 at the gaps; None at the allowed zero."""
    pre, per = an['pre'], an['per']
    S, n, i = {0}, 0, 0
    while n <= N:
        n += pre[i] if i < len(pre) else per[(i - len(pre)) % len(per)]
        S.add(n)
        i += 1
    Z = set([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or []))
    return [None if n in Z else 0 if n in S else 1 for n in range(1, N + 1)]


def _hnf_mod9(rows, N):
    """Hermite normal form (rows, over Z) of the module generated by rows and 9 Z^N; the rows which are 0 modulo 9 are dropped."""
    Mt = matrix(ZZ, [list(r) for r in rows] + [[9 if i == j else 0 for j in range(N)] for i in range(N)])
    Hh = Mt.hermite_form(include_zero_rows=False)
    return [list(r) for r in Hh.rows() if any(x % 9 for x in r)]


def _express(H, v):
    """Coefficients of v in the HNF rows H (modulo 9 Z^N), or None if v is not in the module."""
    v = [int(x) % 9 for x in v]
    coef = []
    for h in H:
        c = next(k for k, x in enumerate(h) if x)
        if v[c] % h[c]:
            return None
        lam = v[c] // h[c]
        coef.append(lam)
        if lam:
            v = [(a - lam * b) % 9 for a, b in zip(v, h)]
    return coef if not any(v) else None


def minimize_observable(Ms, funcs):
    """The observable quotient of the automaton V -> M_e V, outputs f(V) mod 9: a Z-basis H (HNF) of the module O generated by the
    f M_w (all words w) and 9 Z^N; transition matrices T_e with (h_i M_e) = sum_k T_e[i][k] h_k mod 9 Z^N; and each f in this basis.
    The state h(V) = (h_i . V mod 9)_i evolves by T_e, and f(V) = F . h(V) mod 9."""
    N = len(funcs[0])
    gens = [list(f) for f in funcs]
    H = _hnf_mod9(gens, N)
    while True:
        new = []
        for h in H:
            for Mx in Ms:
                w = [int(x) % 9 for x in (vector(ZZ, h) * Mx)]
                if _express(H, w) is None:
                    new.append(w)
        if not new:
            break
        H = _hnf_mod9(H + new, N)
    # y = (h_i . V); y'_i = h_i . (M V) = (h_i M) . V = sum_k T[i][k] (h_k . V): so the matrix acting on y is T itself
    Ts = [[[row[k] for k in range(len(H))] for row in [ _express(H, [int(x) % 9 for x in (vector(ZZ, h) * Mx)]) for h in H]] for Mx in Ms]
    Fs = [_express(H, [int(x) % 9 for x in f]) for f in funcs]
    return H, Ts, Fs
