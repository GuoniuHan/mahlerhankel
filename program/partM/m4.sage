# m4.sage -- Method M4 (Part M of the paper, Section M:sec:M4): a prime p and rhobar = rho mod p of degree <= 4.
# Defines functions only.  Used by certM4.sage (the certificate); hyp_M4(rho, p) tests the hypothesis of Theorem M4 for a given rho.
#
# Over K = F_p, P = rhobar = 1 + c1 x + ... + c4 x^4 (degree <= 4 = b - 1), Gbar = prod_t P(x^(5^t)).
# Letters L(n) = (u_n, v_{n-1}), n >= 1, of the J-fraction  Gbar = v_0/(1 + u_1 x - v_1 x^2/(1 + u_2 x - ...)).
# The block recurrence (Lemma M:lem:rec5 = [HanJF, Algorithm II] for d = 5, the formulas of [HanBA, Prop. rec5]):
#   (L(5k+6), ..., L(5k+10)) = Phi(L(k+2); L(5k+1), ..., L(5k+5)),   k >= 0,
# and the initial block L(1..5) = the same formulas with k = -1, V_5 := 0, u_{k+2} := u_1 = -c1, v_0 = 1.
# By [HanJF, Thm 17] (Theorem M:th:HJF), Gbar is normal iff the recurrence never produces v_n = 0.
# Certificate (Proposition M:prop:verif): a 5-automaton for n -> L(n) (guessed from the first terms, least significant digit
# first), and a finite closure check that it satisfies the recurrence, the initial block, and has no v = 0.


def _phi5(F, c, lam, prev, init=False):
    """The block map Phi of Lemma M:lem:rec5.  lam = L(k+2) = (u_{k+2}, v_{k+1}); prev = (L(5k+1), ..., L(5k+5)).
    Returns (L(5k+6), ..., L(5k+10)), or None if a denominator or a new v vanishes.
    init=True: the initial block (k = -1): V5 = 0, u_{k+2} = -c1; prev is ignored."""
    c1, c2, c3, c4 = [F(a) for a in c]
    if init:
        V5, uk2 = F(0), -c1
        U2 = U3 = U4 = V2 = V3 = F(0)
    else:
        U1, U2, U3, U4, U5 = [l[0] for l in prev]
        V1, V2, V3, V4 = [l[1] for l in prev[1:]]          # L(5k+j+1) = (u_{5k+j+1}, v_{5k+j})
        den = V1 * V2 * V3 * V4
        if den == 0:
            return None
        V5, uk2 = lam[1] / den, lam[0]
        if V5 == 0:
            return None
    U6 = -c1
    V6 = c2 - c1 ** 2 - V5
    if V6 == 0:
        return None
    W = (c2 * U6 + c3 - (U2 + U3 + U4) * V5) / V6
    Z = ((U2 * U3 + U2 * U4 + U3 * U4 - V2 - V3) * V5 - c3 * U6 - c4) / V6
    Y = ((U2 * U3 * U4 - U4 * V2 - U2 * V3) * V5 - c4 * U6 + uk2) / V6
    U7 = c1 - W
    V7 = U7 * W - Z - c2
    if V7 == 0:
        return None
    U8 = W + (U7 * Z + Y + c3) / V7
    V8 = (W - U8) * U8 + Z - (U7 * Y + c4) / V7
    if V8 == 0:
        return None
    U10 = -((U7 * U8 - V7) * Y + c4 * U8) / (V7 * V8)
    U9 = W - U8 - U10
    V9 = U9 * U10 + (U7 * Y + c4) / V7
    if V9 == 0:
        return None
    return ((U6, F(1) if init else V5), (U7, V6), (U8, V7), (U9, V8), (U10, V9))


def letters5(F, c, N):
    """[None, L(1), ..., L(n)] with n >= N, or None if some v_m vanishes on the way."""
    b = _phi5(F, c, None, None, init=True)
    if b is None:
        return None
    L, k = [None] + list(b), 0
    while 5 * k + 10 <= N:
        b = _phi5(F, c, L[k + 2], L[5 * k + 1:5 * k + 6])
        if b is None:
            return None
        L += list(b)
        k += 1
    return L


def _guess(L, M):
    """5-automaton (delta, out) for n -> L(n), least significant digit first, from the 5-kernel (prefixes of length M)."""
    N = len(L)
    states, key, delta = [(1, 0)], {}, []

    def pre(a, r):
        return None if a * (M - 1) + r >= N else tuple(L[a * n + r] for n in range(M))
    key[pre(1, 0)] = 0
    i = 0
    while i < len(states):
        a, r = states[i]
        row = []
        for dig in range(5):
            ch = (a * 5, r + dig * a)
            pf = pre(*ch)
            if pf is None:
                return None
            if pf not in key:
                key[pf] = len(states)
                states.append(ch)
            row.append(key[pf])
        delta.append(row)
        i += 1
    return delta, [L[r] for (a, r) in states]


def _ev(delta, out, q, n):
    while n:
        q = delta[q][n % 5]
        n //= 5
    return out[q]


def _verify(F, c, delta, out):
    """Checks (0)-(3) of Proposition M:prop:verif.  Returns (number of states, number of tuples) or a string (failure)."""
    if any(out[delta[q][0]] != out[q] for q in range(len(delta))):                    # (0) leading zeros
        return 'leading-zero condition'
    if tuple(_ev(delta, out, 0, n) for n in range(1, 6)) != _phi5(F, c, None, None, init=True):   # (1)
        return 'initial block'
    q0 = 0
    tau = tuple([(delta[q0][r], 0) for r in range(1, 5)] + [(delta[q0][0], 1)] + [(q0, 2)]
                + [(delta[q0][r], 1) for r in range(1, 5)] + [(delta[q0][0], 2)])
    seen, stack = {tau}, [tau]
    while stack:                                                                          # (2) the closure C(tau_0)
        t = stack.pop()
        vals = [_ev(delta, out, q, a) for (q, a) in t]
        if None in vals:
            return 'undefined letter'
        if _phi5(F, c, vals[5], vals[:5]) != tuple(vals[6:]):
            return 'recurrence fails'
        for r in range(5):
            nt = tuple((delta[q][(r + a) % 5], (r + a) // 5) for (q, a) in t)
            if nt not in seen:
                seen.add(nt)
                stack.append(nt)
    reach, fr = set(), [(q0, False)]                                                      # (3) no v = 0
    vis = set(fr)
    while fr:
        q, ok = fr.pop()
        if ok:
            reach.add(q)
        for r in range(5):
            nx = (delta[q][r], r != 0)
            if nx not in vis:
                vis.add(nx)
                fr.append(nx)
    if any(out[q] is None or out[q][1] == 0 for q in reach):
        return 'a v vanishes'
    return (len(delta), len(seen))


def m4_certificate(p, c, Ns=(70000, 2000000), Ms=(8, 16, 32)):
    """c = (c1, c2, c3, c4) mod p.  Returns (states, tuples, delta, out) if Proposition M:prop:verif applies, else a string.
    The automaton is guessed from the first N letters (N in Ns, the next one only when the kernel needs more terms);
    the guess is then verified, so the size of N plays no role in the proof."""
    F = GF(p)
    c = [F(a) for a in list(c) + [0] * (4 - len(c))]
    for N in Ns:
        L = letters5(F, c, N)
        if L is None:
            return 'a v vanishes before n = %d' % N
        st = 'no automaton found'
        for M in Ms:
            g = _guess(L, M)
            if g is None:
                st = 'not enough data (N = %d, M = %d)' % (N, M)
                break
            st = _verify(F, c, *g)
            if not isinstance(st, str):
                return st + g
        if not st.startswith('not enough data'):
            return st
    return st


_M4 = {}


def hyp_M4(rho, p):
    """Theorem M4: p prime, deg(rho mod p) <= 4, and the certificate of Proposition M:prop:verif exists for rho mod p."""
    p = int(p)
    cl = [int(a) % p for a in rho]
    while len(cl) > 1 and cl[-1] == 0:
        cl.pop()
    if len(cl) > 5 or not is_prime(p):
        return False
    key = (p, tuple(cl[1:] + [0] * (5 - len(cl))))
    if key not in _M4:
        _M4[key] = not isinstance(m4_certificate(p, key[1]), str)
    return _M4[key]
