# autoG.sage -- Method G4/G5 for b = 3, f = G (s = 0): the 3-adic law at the gaps of the continued fraction of Gbar, decided by a FINITE automaton.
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


def analyse_G(rho, check=True, shift=0, zero_at=None):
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
        return dict(applies=True, ok=True, states=0, pre=[1] * len(pre), per=[1] * len(per), why='no gap (method P)', zero_j=[], excused=[])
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

    def Lam_direct(F):
        return sum(Z9(F[m]) * f9[m] for m in range(F.degree() + 1)) if F else Z9(0)
    # gaps of the pre-period (and the first period, as a check): direct
    # the gaps of the pre-period and of the first period (k = 0) with Lambda_j = 0 mod 9 are EXCUSED: finitely many n, where the
    # caller checks H_n != 0 by an exact computation; the law v_3(H_n) = [n gap] is then claimed only outside them.
    for j in range(0, j0 + l):
        if A[j].degree() >= 2 and j not in zj:
            Q = _lift(q[j])
            if Lam_direct(Q * Q) == 0:
                zj.add(j)
    excused = sorted(n for j in zj for n in range(q[j].degree() + 1, q[j + 1].degree()))   # the points of the excused gaps (first occurrence):
    # there the automaton says nothing; the caller checks H_n != 0 (n not a zero) by an exact computation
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
    import numpy as _np
    N3 = 3 * nW
    cl = [int(c) % 9 for c in rho]
    def lamshift_np(Yp, t):
        """Lam(z^t Yp S(z^3)) = sum_t' w_t' Lam(z^t' S): the vector w over W (ints mod 9)."""
        w = [0] * nW
        for a0, ya in enumerate(Yp.list()):
            ya = int(ya) % 9
            if not ya:
                continue
            a_ = t + a0
            for i in range(a_ % 3, r + 1, 3):
                if cl[i]:
                    tp = (a_ - i) // 3
                    assert tlo <= tp <= thi, 'window too small'      # tlo <= -r/2 and thi >= deg/2: never fails
                    w[tp - tlo] = (w[tp - tlo] + ya * cl[i]) % 9
            for i in range(a_ % 3 - 3, -1, -3):
                pass
        return w
    Ms = []
    for e in range(3):
        a3, a0, b3, b0 = Y[e]
        comb = [((a3 * a3), 2 * a3 * a0, (a0 * a0)),
                ((a3 * b3), (a3 * b0 + a0 * b3), (a0 * b0)),
                ((b3 * b3), 2 * b3 * b0, (b0 * b0))]
        Mx = _np.zeros((N3, N3), dtype=_np.int64)
        for sp in range(3):
            for t in W:
                row = sp * nW + (t - tlo)
                for s_ in range(3):
                    if comb[sp][s_]:
                        Mx[row, s_ * nW:(s_ + 1) * nW] += _np.array(lamshift_np(comb[sp][s_], t), dtype=_np.int64)
        Ms.append(Mx % 9)
    V0 = _np.array([0] * (2 * nW) + [int(g9[t]) if t >= 0 else 0 for t in W], dtype=_np.int64)
    funcs = []
    for X in Xs:
        f = _np.zeros(N3, dtype=_np.int64)
        for s_ in range(3):
            for t0, xc in enumerate(X[s_].list()):
                if int(xc) % 9:
                    f[s_ * nW + (t0 - shift - tlo)] += int(xc)         # L_f(z^t0 S) = L_G(z^(t0 - shift) S)
        funcs.append(f % 9)
    F = _np.array(funcs, dtype=_np.int64)
    # k = 0 is the convergent c itself, already treated above (tested directly, or excused); k >= 1: the orbit of {M_1 V_0, M_2 V_0}
    start = [Ms[1].dot(V0) % 9, Ms[2].dot(V0) % 9]
    seen = set()
    todo = []
    for v in start:
        k_ = v.astype(_np.uint8).tobytes()
        if k_ not in seen:
            seen.add(k_)
            todo.append(v)
    while todo:
        v = todo.pop()
        if (F.dot(v) % 9 == 0).any():
            c = classes[int(_np.argmax(F.dot(v) % 9 == 0))]
            return dict(applies=True, ok=False, states=len(seen), bad_class=c, pre=[a.degree() for a in pre], per=[a.degree() for a in per])
        for Mx in Ms:
            v2 = Mx.dot(v) % 9
            k_ = v2.astype(_np.uint8).tobytes()
            if k_ not in seen:
                seen.add(k_)
                todo.append(v2)
                if len(seen) > 30000:
                    todo = None
                    break
        if todo is None:
            break
    if todo is None:                                   # the full orbit is large: minimal automaton (observable quotient), then the orbit
        Hh, Ts, Fs = minimize_observable([matrix(ZZ, Mx.tolist()) for Mx in Ms], [vector(ZZ, f.tolist()) for f in funcs])
        Hm = _np.array(Hh, dtype=_np.int64) % 9
        Tm = [_np.array(T, dtype=_np.int64) for T in Ts]
        Fm = _np.array(Fs, dtype=_np.int64)
        seen = set()
        todo = []
        for v in start:
            y = Hm.dot(v) % 9
            k_ = y.astype(_np.uint8).tobytes()
            if k_ not in seen:
                seen.add(k_)
                todo.append(y)
        while todo:
            y = todo.pop()
            if (Fm.dot(y) % 9 == 0).any():
                c = classes[int(_np.argmax(Fm.dot(y) % 9 == 0))]
                return dict(applies=True, ok=False, states=len(seen), bad_class=c, pre=[a.degree() for a in pre], per=[a.degree() for a in per])
            for T in Tm:
                y2 = T.dot(y) % 9
                k_ = y2.astype(_np.uint8).tobytes()
                if k_ not in seen:
                    seen.add(k_)
                    todo.append(y2)
                    if len(seen) > 2000000:
                        return dict(applies=True, ok=None, why='too many states')
    H = []
    return dict(applies=True, ok=True, states=len(seen), dim=len(H), pre=[a.degree() for a in pre], per=[a.degree() for a in per], zero_j=sorted(zj), excused=excused)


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
    Z = set([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or [])) | set(an.get('excused') or [])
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
