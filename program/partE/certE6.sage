# certE6.sage -- the finite exact computation in the proof of Theorem E6 (Part E of the paper, Section 8, Step 4).   sage certE6.sage   (a few seconds)
# For a in F_3, Y_a in F_3[[x]] is the solution of (1 + x^2) Y = 1 + a x + x^3 Y(x^2).  The program proves that the H-fraction of Y_a over F_3 is
#     Y_a = 1/(U_0 - v_0 x^2/(U_1 - v_1 x^2/(U_2 - ...))),   U_j = 1 - u_j x,  v_j != 0,
# by the emit/consume process of Part E of the paper, Section 8, Step 4 (the moves of Lemma 1, Section 6.1), over the finite field F_3:
#   invariant T_o = M(T_i(x^2)), where T_0 = Y_a and T_j = 1/(U_j - v_j x^2 T_(j+1));
#   emit (Lemma (b)) when M(T) mod x^3 is the same for every T in 1 + x^2 F_3[[x^2]]; otherwise consume (Lemma (a)) the letter (u_i, v_i), i < o.
# It explores the PRODUCT STATES (M up to a factor in F_3(x)^*, min(o - i, CAP)) reachable from the start, where a consumption may use ANY letter
# of the set E of letters (u, v); E is the least set closed under emission (a consumed letter is always a letter emitted before).
# It checks: (i) finitely many product states; (ii) every emission has v != 0; (iii) a consumption never happens with o - i = 0.
F3 = GF(3)
Px.<x> = F3[]
Pt.<t1, t2, t3> = F3[]
Q.<X> = Pt[]
CAP = 6
LETTERS = [(u, v) for u in F3 for v in F3 if v != 0]

def normalize(M):
    g = gcd([e for e in M if e != 0])
    M = tuple(e // g for e in M)
    lc = next(e for e in M if e != 0).leading_coefficient()
    return tuple(e / lc for e in M)

def emission(M):
    """(u, w) if M(T) = 1 + u x + w x^2 mod x^3 for every T in 1 + x^2 F_3[[x^2]], else None (exact, as in Part E of the paper Section 6.1)."""
    A, B, C, D = [Q(e.list()) for e in M]
    T = 1 + t1 * X ^ 2 + t2 * X ^ 4 + t3 * X ^ 6            # the true T differs by O(x^8)
    num, den = A * T + B, C * T + D
    if den == 0: return None
    e = min(i for i, c in enumerate(den.list()) if c != 0)
    if e > 5 or den[e].degree() > 0: return None              # leading coefficient must be a nonzero constant
    if any(num[i] != 0 for i in range(min(e, num.degree() + 1))): return None
    n = [num[e + k] for k in range(3)]; d = [den[e + k] for k in range(3)]
    c0 = n[0] / d[0]; c1 = (n[1] - c0 * d[1]) / d[0]; c2 = (n[2] - c0 * d[2] - c1 * d[1]) / d[0]
    if any(Pt(c).degree() > 0 for c in (c0, c1, c2)): return None
    assert c0 == 1, 'constant term != 1'
    return F3(c1), F3(c2)

def run(a, E):
    """BFS over product states; consumption letters taken from E.  Returns (states, emitted letters, failures)."""
    M0 = normalize((x ^ 3, 1 + a * x, Px(0), 1 + x ^ 2))
    start = (M0, 0)
    seen = {start}; todo = [start]; emitted = set(); bad = []
    while todo:
        M, gap = todo.pop()
        em = emission(M)
        if em is not None:
            u, w = em; v = w - u ^ 2
            if v == 0: bad.append(('v = 0', M)); continue
            emitted.add((u, v))
            U = 1 - u * x
            A, B, C, D = M
            nxt = [(normalize((U * A - C, U * B - D, v * x ^ 2 * A, v * x ^ 2 * B)), min(gap + 1, CAP))]
        else:
            if gap == 0: bad.append(('consume with o = i', M)); continue
            nxt = []
            for (u, v) in E:
                A, B, C, D = M
                Ux2 = 1 - u * x ^ 2
                nxt.append((normalize((-v * x ^ 4 * B, A + Ux2 * B, -v * x ^ 4 * D, C + Ux2 * D)), gap - 1))
        for s in nxt:
            if s not in seen:
                seen.add(s); todo.append(s)
                assert len(seen) < 200000, 'too many states'
    return seen, emitted, bad

for a in F3:
    E = set()
    while True:                                                # least fixed point: E = letters emitted when consuming from E
        seen, emitted, bad = run(a, E)
        if emitted <= E: break
        E |= emitted
    mats = {s[0] for s in seen}
    print('a = %s: %d product states, %d matrices (max degree %d), letters E = %s, failures: %d'
          % (a, len(seen), len(mats), max(max(e.degree() for e in M) for M in mats), sorted(E), len(bad)))
    assert not bad
print('certificate OK: for every a in F_3 the H-fraction of Y_a has all k_j = 0 and all v_j != 0')
