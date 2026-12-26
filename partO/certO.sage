# certO.sage -- certificate for Proposition "per2" of Part O of the paper (b = 5, f = (G-1)/x): for each of the 256 polynomials rho of the search with the recorded
# law v_5(H_n) = (0 1)^* (n odd: 1), there is a gap n in {521, 781} with v_5(H_n) >= 2.   Run: sage certO.sage   (a few seconds)
#
# By the gap lemma (lem:gap) with r = 1: if n = s_j + 1 is a gap and Lambda_j = L_f(Q_j^2) = sum_{i,l} Q_i Q_l g_{i+l+1} = 0 mod 25, Q_j any lift of degree s_j
# of the convergent denominator q_j over F_5, then v_5(H_n) >= 2.  Lambda_j mod 25 depends only on rho mod 25.
import json, os, sys
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
K = GF(5); R.<z> = PolynomialRing(K); Z25 = Integers(25); S.<x> = PolynomialRing(Z25)
MAXN = 781


def coeffs_G(rho, N):
    """g_0, ..., g_N modulo 25, G = prod_k rho(x^(5^k))."""
    F = S(1); k = 1
    while k <= N:
        F = (F * S({i * k: c for i, c in enumerate(rho) if i * k <= N})).truncate(N + 1); k *= 5
    return [F[i] for i in range(N + 1)]


def denominators(f, degs):
    """{s: q_j with deg q_j = s, and deg a_{j+1}} for s in degs: continued fraction of sum f_m z^(-m-1) over F_5 (Euclid on z^N and the truncation)."""
    N = len(f)
    r0, r1 = z^N, R([K(c) for c in reversed(f)])        # u = r1/r0 up to O(z^(-N-1)): exact for the convergents with s_j + s_{j+1} <= N
    q0, q1 = R(0), R(1); out = {}
    while r1 != 0 and 2 * q1.degree() <= N - 4:
        a, r = r0.quo_rem(r1)
        if q1.degree() in degs:
            out[q1.degree()] = (q1, a.degree())
        q0, q1 = q1, a * q1 + q0
        r0, r1 = r1, r
    return out


def Lambda(q, g):
    Q = S([Z25(c.lift_centered()) for c in q.list()])
    return sum(c * g[m + 1] for m, c in enumerate((Q * Q).list()))


recs = [json.loads(l) for l in open(HERE + '/out/laws_L1.jsonl')]
recs = [r for r in recs if r['law'] == 'L1' and r['p'] == 5]
count = {}; bad = []; cache = {}
for r in recs:
    rho = [int(c) for c in r['rho']]; key = tuple(c % 25 for c in rho)
    if key not in cache:
        g = coeffs_G(rho, 2 * MAXN + 20)
        D = denominators(g[1:], (520, 780))
        res = None
        for s in (520, 780):
            if s in D and D[s][1] >= 2 and Lambda(D[s][0], g) == 0:
                res = s + 1; break
        cache[key] = res
    if cache[key] is None:
        bad.append(rho)
    count[cache[key]] = count.get(cache[key], 0) + 1
print('%d polynomials, %d classes modulo 25; first gap n in {521, 781} with Lambda_j = 0 mod 25: %s' % (len(recs), len(cache), count))
print('CERTIFIED' if len(recs) == 256 and not bad else 'FAILED: %s' % bad[:5])
