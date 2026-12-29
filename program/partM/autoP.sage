# autoP.sage -- the automaton at the home prime p = b (here b = 5) for the gaps of the continued fraction of Gbar, when Gbar is QUADRATIC.
# Defines functions only.  The prime is PB (= the base b); the modulus is PB^2.  Ported from ../partG/autoG.sage (b = 3) and made general in p.
#   Mod p, G(x^p) = G(x)^p, so rho Gbar^(p-1) = 1.  For p = 5: Gbar^4 = 1/rhobar.  If rhobar = sigma^2 (sigma(0) = 1, sigma not a square), then Gbar^2 = 1/sigma and
#   u = sum_m fbar_m z^(-m-1) is quadratic over F_p(z): its continued fraction [0; a_1, ...] is periodic (a repeated state is a certificate).
#   Gap lemma (mod p^2): v_p(H_n) = 0 iff n = s_j; at a gap after s_j (d = deg a_(j+1) >= 2): v_p(H_(s+r)) >= min(r, d-r), and for r in {1, d-1}:
#   v_p(H_(s+r)) = 1 iff Lambda_j = L_f(Q_j^2) != 0 mod p^2 (Q_j a lift of q_j of degree s_j).
#   Automaton: M^k = alpha_k M + beta_k I; in char p, M^(pk+e) = alpha_k(z^p) M^(p+e) + beta_k(z^p) M^e; transfer from G = rho G(x^p):
#   L_G(z^a S(z^p)) = sum_(i = a mod p) c_i L_G(z^((a-i)/p) S).  State V_k = (L_G(z^t A_k^2), L_G(z^t A_k B_k), L_G(z^t B_k^2))_(t in W) mod p^2.
import numpy as _np
PB = 5
MOD = PB * PB
_FP = GF(PB)
_Pz = PolynomialRing(_FP, 'z')
_Zz = PolynomialRing(ZZ, 'z')


def rho_bar(rho):
    return _Pz([int(c) % PB for c in rho])


def sigma_of(rho):
    """sigma with rhobar = sigma^(p-1)/2 ... for p = 5: rhobar = sigma^2, sigma(0) = 1; None if rhobar is not a square."""
    rb = rho_bar(rho)
    if rb.degree() < 1:
        return None
    if PB == 3:                                  # Gbar^2 = 1/rhobar
        return rb
    if PB == 5:                                  # Gbar^4 = 1/rhobar: quadratic iff rhobar = sigma^2
        if not rb.is_square():
            return None
        s = rb.sqrt()
        return s / s(0)
    raise ValueError('only p = 3, 5')


def cf_polys(sigma, maxsteps=20000, shift=0):
    """Partial quotients a_1, a_2, ... (polynomials over F_p) of u = sum_m f_m z^(-m-1), f = x^shift Gbar, Gbar^2 = 1/sigma, as (pre, per): exact
    (a repeated state (P, Q) of the quadratic continued fraction).  None if Gbar is rational (sigma a square)."""
    R = sigma.parent()
    z = R.gen()
    d = sigma.degree()
    star = sigma.reverse()
    star = star / star.leading_coefficient()
    if d < 1 or star.is_square() or sigma.is_square():
        return None
    e = max(0, 2 * shift + 2 - d)
    D = z ** (d - 2 * shift - 2 + 2 * e) * star
    Q = z ** e * star
    P = R(0)
    h = D.degree() // 2
    S = PowerSeriesRing(R.base_ring(), 't', default_prec=h + 2)
    r = S(D.reverse()).add_bigoh(h + 1).sqrt()
    if r[0] != 1:
        r = r / r[0]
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
    """Balanced lift of a polynomial over F_p (coefficients in -(p-1)/2 .. (p-1)/2)."""
    h = PB // 2
    return _Zz([(lambda v: v - PB if v > h else v)(int(c)) for c in f.list()]) if f else _Zz(0)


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


def g_mod(rho, L, m=None):
    m = MOD if m is None else m
    g = [0] * L
    g[0] = 1
    for n in range(1, L):
        t = 0
        for i in range(n % PB, min(len(rho) - 1, n) + 1, PB):
            if rho[i]:
                t += rho[i] * g[(n - i) // PB]
        g[n] = t % m
    return g


def analyse_P(rho, shift=0, zero_at=None, cap=30000):
    """The law v_p(H_n(f)) = [n is a gap] (f = x^shift G) for rho with rhobar a square (Gbar quadratic): dict with 'applies', 'ok' (True: proved
    outside the excused points; False: fails at a gap of the periodic part; None: not decided), 'pre', 'per' (degrees), 'excused' (points of the gaps of
    the first period where Lambda_j = 0 mod p^2, and the gaps of the allowed zeros; the caller checks H_n != 0 there exactly)."""
    sg = sigma_of(rho)
    if sg is None:
        return dict(applies=False, why='rhobar not a square (Gbar of degree 4)' if rho_bar(rho).degree() >= 1 else 'rho = 1 mod p')
    cf = cf_polys(sg, shift=shift)
    if cf is None:
        return dict(applies=False, why='Gbar rational (rhobar a 4th power)')
    pre, per = cf
    degs = [a.degree() for a in pre + per]
    if max(degs) > 3:
        return dict(applies=False, why='a partial quotient of degree >= 4', pre=[a.degree() for a in pre], per=[a.degree() for a in per])
    if max(degs[1:] if shift == 1 else degs) == 1:
        return dict(applies=True, ok=True, states=0, pre=[a.degree() for a in pre], per=[a.degree() for a in per], why='no gap (method P)', excused=[])
    cm = [int(c) % MOD for c in rho]
    r = len(rho) - 1
    l, j0 = len(per), len(pre)
    A = pre + per * 3
    J = j0 + 2 * l + 1
    q, p = _convergents(A, J)
    smax = q[J].degree()
    gm = g_mod(rho, 2 * smax + 10)
    fm = [gm[m - shift] if m - shift >= 0 else 0 for m in range(2 * smax + 9)]
    zj = set()
    for m in ([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or [])):
        zj.add(next(j for j in range(J) if q[j].degree() < m < q[j + 1].degree()))

    def Lam_direct(F):
        return sum(int(F[m]) * fm[m] for m in range(F.degree() + 1)) % MOD if F else 0
    for j in range(0, j0 + l):
        if A[j].degree() >= 2 and j not in zj:
            Q = _lift(q[j])
            lam = Lam_direct(Q * Q)
            assert lam % PB == 0, 'gap lemma: Lambda_j must be divisible by p'
            if lam == 0:
                zj.add(j)
    excused = sorted(n for j in zj for n in range(q[j].degree() + 1, q[j + 1].degree()))
    M = identity_matrix(_Pz, 2)
    for i in range(j0, j0 + l):
        M = M * matrix(_Pz, [[A[i], 1], [1, 0]])
    tau, delta = M.trace(), M.det()
    ae = [_ab(tau, delta, e) for e in range(2 * PB)]
    Y = []
    for e in range(PB):
        a3, b3 = [_lift(x) for x in ae[PB + e]]
        a0, b0 = [_lift(x) for x in ae[e]]
        Y.append((a3, a0, b3, b0))
    classes = [c for c in range(j0, j0 + l) if A[c].degree() >= 2]
    if not classes:
        return dict(applies=True, ok=True, states=0, pre=[a.degree() for a in pre], per=[a.degree() for a in per], excused=excused)
    Xs = []
    for c in classes:
        Q1, Q0 = _lift(q[c + l]), _lift(q[c])
        Xs.append((Q1 * Q1, 2 * Q1 * Q0, Q0 * Q0))
    degY = max(max((y * yy).degree() for y in Yt for yy in Yt if y and yy) for Yt in Y)
    degX = max(x.degree() for X in Xs for x in X if x)
    tlo = min(-(r // (PB - 1)) - 2, -shift - 1)
    thi = max(degY // (PB - 1) + 1, degX - shift) + 1
    W = list(range(tlo, thi + 1))
    nW = len(W)
    N3 = 3 * nW

    def lamshift(Yp, t):
        """L_G(z^t Yp S(z^p)) = sum_t' w_t' L_G(z^t' S): the vector w over W (mod p^2)."""
        w = [0] * nW
        for a0, ya in enumerate(Yp.list()):
            ya = int(ya) % MOD
            if not ya:
                continue
            a_ = t + a0
            for i in range(a_ % PB, r + 1, PB):
                if cm[i]:
                    tp = (a_ - i) // PB
                    assert tlo <= tp <= thi, 'window too small'
                    w[tp - tlo] = (w[tp - tlo] + ya * cm[i]) % MOD
        return w
    Ms = []
    for e in range(PB):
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
                        Mx[row, s_ * nW:(s_ + 1) * nW] += _np.array(lamshift(comb[sp][s_], t), dtype=_np.int64)
        Ms.append(Mx % MOD)
    V0 = _np.array([0] * (2 * nW) + [int(gm[t]) if t >= 0 else 0 for t in W], dtype=_np.int64)
    funcs = []
    for X in Xs:
        f = _np.zeros(N3, dtype=_np.int64)
        for s_ in range(3):
            for t0, xc in enumerate(X[s_].list()):
                if int(xc) % MOD:
                    f[s_ * nW + (t0 - shift - tlo)] += int(xc)
        funcs.append(f % MOD)
    F = _np.array(funcs, dtype=_np.int64)
    start = [Ms[e].dot(V0) % MOD for e in range(1, PB)]          # k >= 1: the leading digit in base p is 1 .. p-1
    res = _orbit(start, Ms, F, cap)
    if res is None:                                              # large orbit: the observable quotient (HNF mod p^2), then the orbit
        Hh, Ts, Fs = minimize_observable([matrix(ZZ, Mx.tolist()) for Mx in Ms], [vector(ZZ, f.tolist()) for f in funcs])
        Hm = _np.array(Hh, dtype=_np.int64) % MOD
        res = _orbit([Hm.dot(v) % MOD for v in start], [_np.array(T, dtype=_np.int64) for T in Ts], _np.array(Fs, dtype=_np.int64), 2000000)
        if res is None:
            return dict(applies=True, ok=None, why='too many states')
    ok, nst, bad = res
    out = dict(applies=True, ok=ok, states=nst, pre=[a.degree() for a in pre], per=[a.degree() for a in per], excused=excused)
    if not ok:
        out['bad_class'] = classes[bad]
    return out


def _orbit(start, Ms, F, cap):
    """Search the orbit of the start vectors under the matrices Ms (mod p^2); (True, size, None) if no output F.v is 0, (False, size, index) if one is,
    None if the orbit has more than cap elements."""
    seen, todo = set(), []
    for v in start:
        k_ = v.astype(_np.uint8).tobytes()
        if k_ not in seen:
            seen.add(k_)
            todo.append(v)
    while todo:
        v = todo.pop()
        o = F.dot(v) % MOD
        if (o == 0).any():
            return False, len(seen), int(_np.argmax(o == 0))
        for Mx in Ms:
            v2 = Mx.dot(v) % MOD
            k_ = v2.astype(_np.uint8).tobytes()
            if k_ not in seen:
                seen.add(k_)
                todo.append(v2)
                if len(seen) > cap:
                    return None
    return True, len(seen), None


def predicted_v(an, N, zero_at=None):
    """[v_p(H_n), n = 1..N] under the law: 0 at the s_j, 1 at the gaps, None at the excused points and the allowed zeros."""
    pre, per = an['pre'], an['per']
    S, n, i = {0}, 0, 0
    while n <= N:
        n += pre[i] if i < len(pre) else per[(i - len(pre)) % len(per)]
        S.add(n)
        i += 1
    Z = set([zero_at] if isinstance(zero_at, (int, Integer)) else (zero_at or [])) | set(an.get('excused') or [])
    return [None if n in Z else 0 if n in S else 1 for n in range(1, N + 1)]


def _hnf_mod(rows, N):
    Mt = matrix(ZZ, [list(r) for r in rows] + [[MOD if i == j else 0 for j in range(N)] for i in range(N)])
    Hh = Mt.hermite_form(include_zero_rows=False)
    return [list(r) for r in Hh.rows() if any(x % MOD for x in r)]


def _express(H, v):
    v = [int(x) % MOD for x in v]
    coef = []
    for h in H:
        c = next(k for k, x in enumerate(h) if x)
        if v[c] % h[c]:
            return None
        lam = v[c] // h[c]
        coef.append(lam)
        if lam:
            v = [(a - lam * b) % MOD for a, b in zip(v, h)]
    return coef if not any(v) else None


def minimize_observable(Ms, funcs):
    """Observable quotient of V -> M_e V with outputs f(V) mod p^2 (HNF over Z of the module of the f M_w and p^2 Z^N)."""
    N = len(funcs[0])
    H = _hnf_mod([list(f) for f in funcs], N)
    while True:
        new = []
        for h in H:
            for Mx in Ms:
                w = [int(x) % MOD for x in (vector(ZZ, h) * Mx)]
                if _express(H, w) is None:
                    new.append(w)
        if not new:
            break
        H = _hnf_mod(H + new, N)
    Ts = [[_express(H, [int(x) % MOD for x in (vector(ZZ, h) * Mx)]) for h in H] for Mx in Ms]
    Fs = [_express(H, [int(x) % MOD for x in f]) for f in funcs]
    return H, Ts, Fs
