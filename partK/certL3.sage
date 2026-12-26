# certL3.sage -- finite certificate: H_n(xG) is prime to p for every n >= 2, for every rho in the class rho0 mod p (b = 3).   sage certL3.sage p=7 rho=1,3,0,0,-2,1
# Method of Theorem E4 of Part E of the paper (base 2, over Q(sqrt3)), here for base 3 and over the finite field K = F_p.
# Everything is exact in K and K[x].  G = prod_k rho(x^(3^k)) mod p, F = x G.
# The H-fraction of F is  F = x/(U_1 - v_1 x^3 T_2),  T_j = 1/(U_j - v_j x^2 T_(j+1))  (j >= 2),  U_j = 1 + u_j x  (j >= 2):
# this is the claim (a J-fraction from j = 2 on, all v_j != 0), and it gives H_n(F) != 0 in K for every n >= 2 (Han 2016, Thm 2.1; Heilermann).
# From G = rho G(x^3):  T_2(x) = (x^6 T_2(x^3) + A/(v_1 x^3)) / rho,  A = rho U_1 - U_1(x^3).
# A "state" M = [[a, b], [c, d]] in K[x]^(2x2) (up to a factor) means T_o(x) = (a T_i(x^3) + b)/(c T_i(x^3) + d), o = output index, i = input index.
#   consume input i:  T_i(x^3) = 1/(U_i(x^3) - v_i x^6 T_(i+1)(x^3)):   M <- M [[0, 1], [-v_i x^6, U_i(x^3)]],   i <- i + 1;
#   emit output o:    T_o = 1/(U_o - v_o x^2 T_(o+1)):                   M <- [[U_o, -1], [v_o x^2, 0]] M,        o <- o + 1;
# an emission is made only when the coefficients of x^0, x^1, x^2 of M(T) are the same for every T in 1 + x^3 K[[x]] (then they are those of T_o).
# Checks: (1) the start; (2) closure of the finite graph of states, the inputs restricted to the words whose factors of length KF are in a finite
# set FK (read on the stream), with every emitted symbol in the alphabet, v != 0, and every emitted factor in FK (and the emitted prefix as assumed);
# (3) i < o at every consumption (an input is consumed only after it was emitted).  As the input stream IS the output stream, induction on o gives
# the J-fraction with v_o != 0 for every o >= 2.
import os, sys
load('../lib/hfrac.sage')
args = dict(a.split('=') for a in sys.argv[1:])
p = int(args.get('p', 7))
rho0 = [int(c) for c in args.get('rho', '1,3,0,0,-2,1').split(',')]
KF = int(args.get('KF', 3))
NSTREAM = int(args.get('N', 1500))
K = GF(p)
P.<x> = K[]
Rt.<t1, t2, t3> = K[]
Pt.<X> = PowerSeriesRing(Rt, default_prec=14)
rho = P(rho0)

# ---- (1) the start: the first H-fraction step of F, exactly (over K)
NP = 60
PS.<y> = PowerSeriesRing(K, default_prec=NP)
G = PS(1).add_bigoh(NP); k = 1
while k < NP:
    G *= PS(rho(y^k)).add_bigoh(NP); k *= 3
hf = h_fraction(y*G, NP - 4)
(v0, k0, U1), (v1, k1, U2) = hf[0], hf[1]
assert v0 == 1 and k0 == 1 and k1 == 0, (v0, k0, k1)
U1 = P(list(U1))
A = rho*U1 - U1(x^3)
assert A % x^3 == 0
M0 = [[x^6, A // x^3 / v1], [P(0), rho]]       # T_2(x) = (x^6 T_2(x^3) + A/(v1 x^3)) / rho
print('p = %d, rho = %s: (1) U_1 = %s, v_1 = %s; T_2(x) = M_0(T_2(x^3)), M_0 = %s' % (p, rho, U1, v1, M0))


def norm(M):
    M = [[P(e) for e in r] for r in M]
    g = gcd([e for r in M for e in r])
    M = [[e // g for e in r] for r in M]
    lc = next(e for r in M for e in r if e != 0).leading_coefficient()
    return tuple(tuple(e / lc for e in r) for r in M)


def tryemit(M):
    """(U_o, v_o) if M(T) = 1 + u x + w x^2 + ... with u, w independent of T in 1 + x^3 K[[x]], else None."""
    (a, b), (c, d) = M
    Tin = 1 + t1*X^3 + t2*X^6 + t3*X^9 + O(X^12)
    num = Pt(a(X))*Tin + Pt(b(X)); den = Pt(c(X))*Tin + Pt(d(X))
    vd = den.valuation()
    if vd > 8 or num.valuation() < vd:
        return None
    lc = den[vd]
    if not lc.is_constant() or lc == 0:
        return None
    out = (num >> vd) / (den >> vd)          # known to O(X^(12 - vd)), 12 - vd >= 4
    co = [out[i] for i in range(3)]
    if any(not c_.is_constant() for c_ in co) or co[0] != 1:
        return None
    u = K(co[1].constant_coefficient()); w = K(co[2].constant_coefficient())
    return (P(1 - u*x), K(w - u^2))          # 1/out = 1 - u x + (u^2 - w) x^2 + ...


def emit(M, Uo, vo):
    (a, b), (c, d) = M
    return norm([[Uo*a - c, Uo*b - d], [vo*x^2*a, vo*x^2*b]])


def consume(M, Ui, vi):
    (a, b), (c, d) = M
    return norm([[-b*vi*x^6, a + b*Ui(x^3)], [-d*vi*x^6, c + d*Ui(x^3)]])


# ---- the stream, produced by the transducer fed with its own output (exact); used only to choose the finite sets
M = norm(M0); stream = {}; o = 2; i = 2
while o < NSTREAM:
    e = tryemit(M)
    if e is not None:
        assert e[1] != 0, ('v = 0 in the stream', o)
        stream[o] = e; M = emit(M, *e); o += 1
    else:
        assert i < o
        M = consume(M, *stream[i]); i += 1
assert all(hf[j][0] == stream[j][1] and P(list(hf[j - 1][2])) == stream[j][0] for j in range(2, len(hf)))   # agrees with the direct H-fraction
symlist = sorted(set(stream.values()), key=str); sid = {sy: n for n, sy in enumerate(symlist)}
word = [sid[stream[j]] for j in range(2, NSTREAM)]
FK = set(tuple(word[n:n + KF]) for n in range(len(word) - KF + 1))
prefix = tuple(word[:KF - 1])
print('    alphabet: %d symbols (U, v) of %d possible; %d factors of length %d' % (len(symlist), p * (p - 1), len(FK), KF))

# ---- (2) closure.  Product state: (M, last < KF inputs, last < KF outputs, o - i capped)
CAP = 8
start = (norm(M0), (), (), 0)
seen = {start}; todo = [start]; cache = {}; nedge = 0; minD = 99
FAILED = False
while todo:
    M, ci, co, Dd = todo.pop()
    if M not in cache:
        cache[M] = tryemit(M)
    e = cache[M]
    succ = []
    if e is not None:
        if not (e in sid and e[1] != 0):
            print('(2) closure FAILS: the transducer writes a new symbol (U, v) = %s or v = 0: NOT CERTIFIED (the guessed alphabet does not close)' % (e,))
            FAILED = True; break
        w = co + (sid[e],)
        if not ((len(w) == KF and w in FK) or (len(w) < KF and w == prefix[:len(w)])):
            print('(2) closure FAILS: the transducer writes the factor %s, which is not among the %d guessed factors: NOT CERTIFIED' % (w, len(FK)))
            FAILED = True; break
        succ.append((emit(M, *e), ci, w[-(KF - 1):], min(Dd + 1, CAP)))
    else:
        assert Dd >= 1, 'an input would be consumed before it is emitted'
        minD = min(minD, Dd)
        for j, sy in enumerate(symlist):
            w = ci + (j,)
            if not ((len(w) == KF and w in FK) or (len(w) < KF and w == prefix[:len(w)])):
                continue
            succ.append((consume(M, *sy), w[-(KF - 1):], co, Dd - 1))
    for N in succ:
        nedge += 1
        if N not in seen:
            seen.add(N); todo.append(N)
    assert len(seen) < 3000000, 'too many states'
if not FAILED:
    print('(2) closure: %d product states, %d edges, %d matrices: every emitted symbol is in the alphabet, v != 0, every emitted factor is in FK'
          % (len(seen), nedge, len(set(t[0] for t in seen))))
    print('(3) at every consumption o - i >= %d (capped at %d)' % (minD, CAP))
    print('ALL CHECKS PASSED: H_n(xG) prime to %d for every n >= 2, for every rho = %s mod %d' % (p, rho, p))
