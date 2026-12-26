# certE4.sage -- the finite computation in the proof of Theorem E4 (Part E of the paper, Section 6).   sage certE4.sage
# Everything is exact, in K = Q(sqrt 3) and K[x].  rho = 1 + sqrt3 x + x^2,  G = prod_k rho(x^(2^k)),  F = x G.
# The H-fraction of F is  F = x/(U_1 - v_1 x^3 T_2),  T_j = 1/(U_j - v_j x^2 T_(j+1))  (j >= 2),  U_j = 1 + u_j x.
# A "state" M = [[a, b], [c, d]] in K[x]^(2x2) (up to a factor) means  T_o(x) = (a T_i(x^2) + b)/(c T_i(x^2) + d)  for the current
# output index o and input index i.  Two moves (Lemma E4.1 of the paper):
#   consume input i:  T_i(x^2) = 1/(U_i(x^2) - v_i x^4 T_(i+1)(x^2)),        M <- M [[0, 1], [-v_i x^4, U_i(x^2)]],     i <- i + 1;
#   emit output o:    T_o = 1/(U_o - v_o x^2 T_(o+1)),                        M <- [[U_o, -1], [v_o x^2, 0]] M,          o <- o + 1,
# where an emission is made only when the coefficients of x^0, x^1, x^2 of M(T) are the same for every T in 1 + x^2 K[[x]].
# The program checks: (1) the start; (2) the closure of the finite graph of states, for inputs restricted to the words whose
# factors of length 3 are in a finite set F3, with every emitted symbol in the finite alphabet, v != 0, every emitted factor in F3,
# and the emitted prefix as assumed; (3) i < o at every consumption (an input is consumed only after it was emitted);
# (4) the block structure: v_o = -1/2 for o = 0 mod 4 (o >= 4), v_o in {sqrt3 - 1, -sqrt3 - 1} for o odd (o >= 5), v_o a unit for o = 2 mod 4.
import os
load('../lib/hfrac.sage')
K.<s> = QuadraticField(3)
P.<x> = K[]
Rt.<t1, t2, t3> = K[]
Pt.<X> = PowerSeriesRing(Rt, default_prec=10)
rho = 1 + s*x + x^2

# ---- (1) the start: the first H-fraction step of F, exactly
NP = 40
PS.<y> = PowerSeriesRing(K, default_prec=NP)
G = PS(1).add_bigoh(NP); k = 1
while k < NP:
    G *= PS(rho(y^k)).add_bigoh(NP); k *= 2
hf = h_fraction(y*G, NP - 4)
(v0, k0, U1), (v1, k1, U2) = hf[0], hf[1]
assert v0 == 1 and k0 == 1 and k1 == 0
U1 = P(list(U1))
A = rho*U1 - U1(x^2)
assert A % x^3 == 0
M0 = [[x^3, A // x^3 / v1], [P(0), rho]]       # T_2(x) = (x^3 T_2(x^2) + A/(v1 x^3)) / rho
print('(1) U_1 =', U1, ', v_1 =', v1, '; T_2(x) = M_0(T_2(x^2)) with M_0 =', M0)

def norm(M):
    M = [[P(e) for e in r] for r in M]
    g = gcd([e for r in M for e in r])
    M = [[e // g for e in r] for r in M]
    lc = next(e for r in M for e in r if e != 0).leading_coefficient()
    return tuple(tuple(e / lc for e in r) for r in M)

def tryemit(M):
    """(U_o, v_o) if M(T) = 1 + u x + w x^2 + ... with u, w independent of T in 1 + x^2 K[[x]], else None."""
    (a, b), (c, d) = M
    Tin = 1 + t1*X^2 + t2*X^4 + t3*X^6 + O(X^8)
    num = Pt(a(X))*Tin + Pt(b(X)); den = Pt(c(X))*Tin + Pt(d(X))
    vd = den.valuation()
    if vd > 5 or num.valuation() < vd:
        return None
    lc = den[vd]
    if lc not in K or lc == 0:
        return None
    out = (num >> vd) / ((den >> vd))       # known to O(X^(8 - vd)), 8 - vd >= 3
    co = [out[i] for i in range(3)]
    if any(c_ not in K for c_ in co) or co[0] != 1:
        return None
    u = K(co[1]); w = K(co[2])
    return (P(1 - u*x), K(w - u^2))         # 1/out = 1 - u x + (u^2 - w) x^2 + ..., so U_o - 1/out = (w - u^2) x^2 + ...

def emit(M, Uo, vo):
    (a, b), (c, d) = M
    return norm([[Uo*a - c, Uo*b - d], [vo*x^2*a, vo*x^2*b]])

def consume(M, Ui, vi):
    (a, b), (c, d) = M
    return norm([[-b*vi*x^4, a + b*Ui(x^2)], [-d*vi*x^4, c + d*Ui(x^2)]])

# ---- the stream, produced by the transducer fed with its own output (exact); used only to choose the finite sets
M = norm(M0); stream = {}; o = 2; i = 2
while o < 1200:
    e = tryemit(M)
    if e is not None:
        stream[o] = e; M = emit(M, *e); o += 1
    else:
        assert i < o
        M = consume(M, *stream[i]); i += 1
assert all(hf[j][0] == stream[j][1] and P(list(hf[j - 1][2])) == stream[j][0] for j in range(2, len(hf)))   # agrees with the direct H-fraction
symlist = sorted(set(stream.values()), key=str); sid = {sy: n for n, sy in enumerate(symlist)}
word = [sid[stream[j]] for j in range(2, 1200)]
KF = 3
F3 = set(tuple(word[n:n + KF]) for n in range(len(word) - KF + 1))
prefix = tuple(word[:KF - 1])
print('    alphabet: %d symbols (U, v); v in' % len(symlist), sorted(set(str(v) for (_, v) in symlist)))
print('    %d factors of length %d' % (len(F3), KF))

# ---- (2) closure.  Product state: (M, last <= 2 inputs, last <= 2 outputs, o - i, o mod 4), with o - i capped.
units = [K(-1), s - 2, -s - 2, 2 - s, 2 + s, K(1)]
CAP = 6
def check_v(om4, v, o):
    if om4 == 0:
        return v == -1/2
    if om4 in (1, 3):
        return v in (s - 1, -s - 1)
    return v in units
start = (norm(M0), (), (), 0, 2)                 # o = i = 2
seen = {start}; todo = [start]; cache = {}; nedge = 0; minD = 99
while todo:
    M, ci, co, Dd, om4 = todo.pop()
    if M not in cache:
        cache[M] = tryemit(M)
    e = cache[M]
    succ = []
    if e is not None:
        sy = e
        assert sy in sid and sy[1] != 0, ('new symbol or v = 0', sy)
        assert check_v(om4, sy[1], None), ('block structure', om4, sy)
        w = co + (sid[sy],)
        assert (len(w) == KF and w in F3) or (len(w) < KF and w == prefix[:len(w)]), ('output factor', w)
        succ.append((emit(M, *sy), ci, w[-(KF - 1):], min(Dd + 1, CAP), (om4 + 1) % 4))
    else:
        assert Dd >= 1, 'an input would be consumed before it is emitted'
        minD = min(minD, Dd)
        for j, sy in enumerate(symlist):
            w = ci + (j,)
            if not ((len(w) == KF and w in F3) or (len(w) < KF and w == prefix[:len(w)])):
                continue
            succ.append((consume(M, *sy), w[-(KF - 1):], co, Dd - 1, om4))
    for N in succ:
        nedge += 1
        if N not in seen:
            seen.add(N); todo.append(N)
    assert len(seen) < 200000
print('(2) closure: %d product states, %d edges, %d matrices: every emitted symbol is in the alphabet, v != 0, every emitted factor is in F3'
      % (len(seen), nedge, len(set(t[0] for t in seen))))
print('(3) at every consumption o - i >= %d (capped at %d): an input is always consumed after it was emitted' % (minD, CAP))
print('(4) block structure: v_o = -1/2 (o = 0 mod 4), v_o = +-sqrt3 - 1 (o odd), v_o a unit (o = 2 mod 4), for all o >= 2')
print('ALL CHECKS PASSED')
