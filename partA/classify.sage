# classify.sage -- the classification of the 256 classes modulo 4 of degree <= 6 (paper: Theorem on the classes of small degree).
# For each class rho_0 (coefficients of x^i, i >= 1: r_i + 2 e_i):
#   'rational'  Phibar is a rational function;   'k>2'  some k_j >= 3: the law holds for no polynomial of the class;
#   'no gap'    all k_j = 0 (proved period);     'none' the finite linear system on tau (gaps s_j <= S, all tau_i that can occur) is inconsistent;
#   'law'       tau^* of least degree among the solutions of the finite system, and Theta = 0 for rho_0 + 4 tau^* (certificate).
#   (the certificate is Theorem 'finite check': automaton of depth k0 and D_j = 1 for j < 2^k0, for every gap class)
# Usage: PART=i/n sage classify.sage
import os, itertools
load('../lib/hfrac.sage'); load('lifting.sage')
PART, NPART = [int(c) for c in os.environ.get('PART', '0/1').split('/')]
S = int(os.environ.get('SMAX', '200')); N = 2 * S + 2
RP = PowerSeriesRing(Integers(64), 's', default_prec=N + 12); s_ = RP.gen()
R4 = PowerSeriesRing(Integers(4), 's', default_prec=N + 6); t4 = R4.gen()
RB = PowerSeriesRing(F2, 'q', default_prec=2 * N + 20); qb = RB.gen()
def phi4(rho, h):
    G = RP(1); k = 0
    while 2 ** k < N + 12:
        G *= RP(sum(Integers(64)(c) * s_ ** (i * 2 ** k) for i, c in enumerate(rho)), prec=N + 12); k += 1
    Gi = [ZZ(c) for c in (~G).padded_list(N + 8)]
    if h == 1: return [(-Gi[k + 2]) % 64 // 2 % 4 for k in range(N)]
    f1 = RP([-c for c in Gi[2:]], N + 5)
    P = [ZZ(c) for c in (f1[0] * ~f1).padded_list(N + 4)]
    return [(-P[k + 2]) % 64 // 2 % 4 for k in range(N)]
def lift4(data):
    n = 0; tot = 0
    while tot <= N + 4 and n < len(data): tot += data[n][0] + 1; n += 1
    G = R4(0)
    for j in range(n - 1, -1, -1):
        nx = data[j + 1][0] if j + 1 < len(data) else 0
        G = t4 ** data[j][0] / (R4([ZZ(c) for c in data[j][1]]) + t4 ** (data[j][0] + 2) * G)
    return [ZZ(c) for c in G.padded_list(N)]
def delta0(i, r, h):
    """delta_tau^{[0]} for tau = x^i, coefficients 0..S."""
    M = N + 8
    f = (qb ** i / RB(r.list())).add_bigoh(M); lam = [F2(0)] * M; e = 1
    fl = f.padded_list(M)
    while e < M:
        for a in range((M - 1) // e + 1):
            if fl[a]: lam[a * e] += 1
        e *= 2
    c = (RB(lam).add_bigoh(M) * RB(r.list())).padded_list(M)
    return [c[2 * k + 2 * h] for k in range(S + 1)]
def analyse(rho):
    h, r, A = mahler(rho); Cb = red2(A[0]).numerator()
    M = 2 * N + 16
    try:
        data = [(ZZ(k), list(U.padded_list(k + 2))) for (v, k, U) in h_fraction(RB(phibar(h, r, Cb, M), prec=M), M - 12)]
    except IndexError:
        data = None
    # Phibar rational  <=>  x^(2h) F^2 + r F + C reducible over F_2(x)  <=>  z^2 + r z + x^(2h) C has a root in F_2[x]
    Z_ = PolynomialRing(Px, 'z'); z = Z_.gen()
    if (z ** 2 + r * z + x ** (2 * h) * Cb).roots(): return ('rational',)
    assert data is not None
    if max(d[0] for d in data) > 2: return ('k>2',)
    H = find_H(h, r, Cb)
    if H is None: return ('no period',)
    D0 = certify(rho, H, relation=False)                   # proves the period
    if not H.gaps: return ('no gap', H)
    Ph, Gm = phi4(rho, h), lift4(data)
    assert all((a - b) % 2 == 0 for a, b in zip(Ph, Gm))
    Z0 = [((a - b) % 4) // 2 for a, b in zip(Ph, Gm)][0::2]
    Q = [Px(1), Px(data[0][1])]; sj = [0]; rows = []; j = 0
    while sj[j] <= S:
        if data[j][0] >= 1: rows.append((sj[j], Q[j]))
        sj.append(sj[j] + data[j][0] + 1)
        Q.append(Px(data[j + 1][1]) * Q[j + 1] + x ** (data[j][0] + data[j + 1][0] + 2) * Q[j]); j += 1
    MQ = matrix(F2, [[q[s - l] if s >= l else 0 for l in range(S + 1)] for s, q in rows])
    I = 2 * S + 2 * h                                      # delta_{x^i}^{[0]} has order >= (i - 2h)/2, so i > I cannot occur
    MD = matrix(F2, [delta0(i, r, h) for i in range(1, I + 1)]).transpose()
    sysm = MQ * MD; rhs_ = vector(F2, [1] * len(rows)) + MQ * vector(F2, Z0[:S + 1])
    ok = lambda d: sysm[:, :d].augment(rhs_).rank() == sysm[:, :d].rank()
    if not ok(I): 
        n0 = next(m for m in range(1, len(rows) + 1) if sysm[:m].augment(rhs_[:m]).rank() > sysm[:m].rank())
        return ('none', H, rows[n0 - 1][0] + h + 1)        # inconsistent already for n <= this value
    d = next(d for d in range(0, I + 1) if ok(d))
    if d > 40: return ('no tau of degree <= 40', H, d)
    v = sysm[:, :d].solve_right(rhs_) if d else []
    tau = [i + 1 for i in range(d) if v[i]]
    L = list(rho) + [0] * max(0, d + 1 - len(rho)); rs = [L[i] + (4 if i in tau else 0) for i in range(len(L))]
    ok_, info = certificate(rs, H)
    return ('law' if ok_ else 'CERTIFICATE FAILS', H, tau, info)
L = [(r, e) for r in ([0, 0], [1, 0], [0, 1], [1, 1]) for e in itertools.product([0, 1], repeat=6)]
LR = [[1] + [(r[i] if i < 2 else 0) + 2 * e[i] for i in range(6)] for r, e in L]
if 'ONLY' in os.environ: LR = [[int(c) for c in w.strip('[]').split(',')] for w in os.environ['ONLY'].split()]      # e.g. ONLY="[1,1,1,0,0,0,0]"
for rho in LR[PART::NPART]:
    a = analyse(rho)
    out = [str(rho).replace(' ', ''), a[0]]
    if len(a) > 1: H = a[1]; out += ['k', H.k, 'U', [u.change_ring(ZZ) for u in H.U], 'T', H.T, 'a', H.a, 'E', H.E] + list(a[2:])
    print(*out, sep=' | ', flush=True)
print('DONE', PART)
