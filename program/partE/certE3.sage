# certE3.sage -- exact computations used in the proof of Theorem E3 (Part E of the paper, Section 5).   sage certE3.sage
# Every statement below is an identity in Z[x], in a localization of Z[x], or in F_2(x) and its quadratic extension F_2(x)(Gammabar),
# checked exactly (no numerical series).  Each check is an assert; the script prints what it proves.
#   rho_0 = 1 - x + x^2 + 2x^3 + 2x^5 (the base of the class),  rhobar = 1 + x + x^2.
RZ.<x> = ZZ[]
F2x.<X> = GF(2)[]
KQ = FractionField(RZ)
rho0 = 1 - x + x^2 + 2*x^3 + 2*x^5
rhob = 1 + X + X^2

# ---- (1) U_0, N_0:  U_0(x^2) - rho_0 U_0 = 2 x^3 N_0
U0 = 1 + x + x^2
N0 = (U0(x^2) - rho0 * U0) / (2 * x^3)
assert N0 in RZ and RZ(N0) == -1 - x - 2*x^2 - x^3 - x^4
N0 = RZ(N0)
Nb = F2x([c % 2 for c in N0.list()])
assert Nb == 1 + X + X^3 + X^4
print('(1) N_0 = -1 - x - 2x^2 - x^3 - x^4, so Nbar = 1 + x + x^3 + x^4')

# ---- (2) the H-fraction of Psibar: period 7, (k_j) = (0,0,0,0,0,0,1), (U_(j+1)) = (1, 1+x, 1+x, 1+x, 1+x, 1, 1+x+x^2), v_j = 1.
# phi(z) = the continued fraction of one period with tail z; Psibar = phi(Psibar) must be the quadratic x^3 z^2 + rhobar z + Nbar = 0.
ks = [0, 0, 0, 0, 0, 0, 1]
Ub = [F2x(1), 1 + X, 1 + X, 1 + X, 1 + X, F2x(1), 1 + X + X^2]
Fz.<z> = FractionField(F2x)[]
phi = z
for j in range(6, -1, -1):
    phi = X ** ks[j] / (Ub[j] + X ** (ks[j] + 2) * phi)
num, den = phi.numerator(), phi.denominator()
quad2 = Fz(den * z - num)
assert quad2.monic() == Fz(X^3 * z^2 + rhob * z + Nb).monic()
print('(2) the fixed points of one period of the H-fraction are the roots of x^3 z^2 + rhobar z + Nbar')

# period matrix and the gap polynomials C_i = Q_(7i+6)
M = identity_matrix(F2x, 2)
for j in range(8, 15):          # one period of the convergent recurrence, j = 8..14 (U_j = Ub[(j-1) mod 7], e_(j-1) = k_(j-2) + k_(j-1) + 2)
    e = ks[(j - 2) % 7] + ks[(j - 1) % 7] + 2
    M = matrix(F2x, 2, 2, [Ub[(j - 1) % 7], X ** e, 1, 0]) * M
Tt = (1 + X)^2 * (1 + X + X^2)
assert M.trace() == Tt and M.det() == X^16
Q = [F2x(1), Ub[0]]
for j in range(2, 21):
    Q.append(Ub[(j - 1) % 7] * Q[j - 1] + X ** (ks[(j - 2) % 7] + ks[(j - 1) % 7] + 2) * Q[j - 2])
C = [Q[6], Q[13], Q[20]]
assert C[0] == (1 + X)^2 and C[1] == Tt * C[0] and C[2] == Tt * C[1] + X^16 * C[0]
print('(3) period matrix: trace (1+x)^2 (1+x+x^2) = T, det x^16; C_0 = (1+x)^2, C_1 = T C_0, so sum C_i t^i = C_0/(1 + T t + x^16 t^2)')

# ---- (4) the lift Gamma (v_0 = 1, v_j = -1, U_j with coefficients 0, 1): a Gamma^2 + b Gamma + c = 0 in Z[x]
U = [RZ(1), 1 + x, 1 + x, 1 + x, 1 + x, RZ(1), 1 + x + x^2]
Pg.<g> = KQ[]
phi = g
for j in range(6, -1, -1):
    phi = x ** ks[j] / (U[j] + x ** (ks[j] + 2) * phi)
qd = phi.denominator() * g - phi.numerator()
qd = qd * lcm([cf.denominator() for cf in qd.list()])
a, b, c = [RZ(qd[2]), RZ(qd[1]), RZ(qd[0])]
g0 = gcd([a, b, c]); a, b, c = a // g0, b // g0, c // g0
if b(0) < 0:
    a, b, c = -a, -b, -c
assert a % x^3 == 0
p = a // x^3
assert p(0) % 2 == 1 and b(0) % 2 == 1
print('(4) a Gamma^2 + b Gamma + c = 0 with')
print('    a = x^3 p, p =', p)
print('    b =', b)
print('    c =', c)
ab, bb, cb = [F2x([t % 2 for t in f.list()]) for f in (a, b, c)]
assert Fz(ab * z^2 + bb * z + cb).monic() == Fz(X^3 * z^2 + rhob * z + Nb).monic()
print('    and (abar, bbar, cbar) is proportional to (x^3, rhobar, Nbar): Gammabar = Psibar')

# ---- arithmetic in Z[x, 1/x, 1/p][Gamma] modulo the quadratic: elements (A, B) = A + B Gamma, A, B in the fraction field
def mul(u, v):
    A1, B1 = u; A2, B2 = v
    # Gamma^2 = -(b Gamma + c)/a
    A = A1 * A2 - B1 * B2 * c / a
    B = A1 * B2 + A2 * B1 - B1 * B2 * b / a
    return (A, B)
def add(u, v):
    return (u[0] + v[0], u[1] + v[1])
def sc(k, u):
    return (k * u[0], k * u[1])
def den_ok(f):
    """f in Z[x, 1/x, 1/p]: its denominator is x^k p^j up to sign."""
    d = KQ(f).denominator()
    while d % x == 0:
        d = d // x
    while d.degree() > 0 and d % p == 0:
        d = d // p
    return d in (1, -1)
def mod2(f, k=1):
    """reduction modulo 2 of f/2^k, for f in Z[x, 1/x, 1/p] with f divisible by 2^k: as an element of F_2(X)."""
    f = KQ(f)
    n, d = f.numerator(), f.denominator()
    assert den_ok(f)
    assert all(t % 2^k == 0 for t in n.list()), 'not divisible'
    nb = F2x([(t // 2^k) % 2 for t in n.list()]); db = F2x([t % 2 for t in d.list()])
    return nb / db
G = (KQ(0), KQ(1))
G2 = mul(G, G)

# ---- (5) betabar: q(z) = a(x^2) z^2 + b(x^2) z + c(x^2) has the root Gamma(x^2); Lemma 3.7: q(Gamma^2) = 2 b(x^2) beta mod 4
G4 = mul(G2, G2)
qG2 = add(add(sc(a(x^2), G4), sc(b(x^2), G2)), (c(x^2), KQ(0)))
# q(Gamma^2) = E + F Gamma, both divisible by 2; then betabar = (E/2 + F/2 Gammabar) / bbar(x^2)
bx2 = F2x([t % 2 for t in b(x^2).list()])
betaA, betaB = mod2(qG2[0]) / bx2, mod2(qG2[1]) / bx2
print('(5) betabar = A_beta + B_beta Gammabar with A_beta =', factor(betaA.numerator()), '/', factor(betaA.denominator()))
print('    B_beta =', betaB if betaB == 0 else (factor(betaB.numerator()), '/', factor(betaB.denominator())))

# ---- (6) Rbar for the base: 2(rho_0 Delta - x^3 Delta(x^2)) = N_0 + x^3 Gamma(x^2) - rho_0 Gamma, x^3 Gamma(x^2) = x^3 Gamma^2 - 2 x^3 beta
x3G2 = sc(x^3, G2)
alpha = N0 + x3G2[0]                    # constant part:  N_0 + x^3 [Gamma^2]_0
betap = x3G2[1] - rho0                  # Gamma part:    x^3 [Gamma^2]_1 - rho_0
Ra = mod2(alpha) + X^3 * betaA
Rb = mod2(betap) + X^3 * betaB
print('(6) Rbar_0 = A + B Gammabar with A =', factor(Ra.numerator()), '/', factor(Ra.denominator()), ' and B =', Rb if Rb == 0 else (factor(Rb.numerator()), '/', factor(Rb.denominator())))

# ---- (7) even and odd parts in F_2(x)(Gammabar); Gammabar^2 = (bbar Gammabar + cbar)/abar
FF = FractionField(F2x)
def eo(r):
    """even and odd parts of r in F_2(x): r = e^2 + x o^2."""
    r = FF(r); n, d = r.numerator(), r.denominator()
    m = n * d
    e = F2x(m.list()[0::2]) if m != 0 else F2x(0); o = F2x(m.list()[1::2]) if m.degree() >= 1 else F2x(0)
    E, O = FF(e) / d, FF(o) / d
    assert E^2 + X * O^2 == r
    return E, O
s_ = FF(ab) / FF(bb)                    # e1^2 + x o1^2 = abar/bbar
e1, o1 = eo(s_)
e0, o0 = eo(FF(cb) / FF(bb))
# Gammabar = (e0 + e1 Gammabar)^2 + x (o0 + o1 Gammabar)^2 ; check it
def fmul(u, v):
    A1, B1 = u; A2, B2 = v
    return (A1 * A2 + B1 * B2 * FF(cb) / FF(ab), A1 * B2 + A2 * B1 + B1 * B2 * FF(bb) / FF(ab))
def fadd(u, v):
    return (u[0] + v[0], u[1] + v[1])
ge, go = (e0, e1), (o0, o1)
chk = fadd(fmul(ge, ge), fmul((FF(X), FF(0)), fmul(go, go)))
assert chk == (FF(0), FF(1))
print('(7) Gammabar = g_e^2 + x g_o^2 with g_e, g_o in F_2(x)(Gammabar) (explicit)')
def eo_ext(S):
    """even and odd parts of S = A + B Gammabar."""
    A, B = S
    Ae, Ao = eo(A); Be, Bo = eo(B)
    aS = fadd((Ae, FF(0)), fadd(fmul((Be, FF(0)), ge), fmul((FF(X) * Bo, FF(0)), go)))
    bS = fadd((Ao, FF(0)), fadd(fmul((Be, FF(0)), go), fmul((Bo, FF(0)), ge)))
    back = fadd(fmul(aS, aS), fmul((FF(X), FF(0)), fmul(bS, bS)))
    assert back == (FF(A), FF(B))
    return aS, bS
aR, bR = eo_ext((Ra, Rb))
# ell(S) = x ((1+x) a + x b + x a^2) / rhobar
inner = fadd(fadd(fmul((FF(1 + X), FF(0)), aR), fmul((FF(X), FF(0)), bR)), fmul((FF(X), FF(0)), fmul(aR, aR)))
c0 = (FF(X) * inner[0] / FF(rhob), FF(X) * inner[1] / FF(rhob))
assert c0[1] == 0, 'Gammabar does not cancel'
c0 = c0[0]
target = FF(X * (X^3 + X + 1) * (X^4 + X^3 + 1) * (X^6 + X^3 + 1)) / FF(rhob)^3
assert c0 == target
print('(8) ell(Rbar_0) = x (x^3+x+1)(x^4+x^3+1)(x^6+x^3+1) / (1+x+x^2)^3: the series Gammabar cancels')

# ---- (9) the trace of c_0 over the roots of X^8 + mu (1 + X + X^3 + X^4)
Rm.<mu> = LaurentPolynomialRing(GF(2))
pw = {0: Rm(0)}
el = {1: 0, 2: 0, 3: 0, 4: mu, 5: mu, 6: 0, 7: mu, 8: mu}
for k in range(1, 9):
    pw[k] = sum((el[i] * pw[k - i] for i in range(1, k)), Rm(0)) + k * el[k]
for k in range(9, 60):
    pw[k] = mu * (pw[k - 8] + pw[k - 7] + pw[k - 5] + pw[k - 4])
for k in range(-1, -60, -1):
    pw[k] = pw[k + 8] / mu + pw[k + 1] + pw[k + 3] + pw[k + 4]
# at a root, rhobar = x^8 / (mu (1+x)^2), so c_0 = mu^3 (1+x)^6 x (x^3+x+1)(x^4+x^3+1)(x^6+x^3+1) / x^24
numc = X * (X^3 + X + 1) * (X^4 + X^3 + 1) * (X^6 + X^3 + 1) * (1 + X)^6
tr = mu^3 * sum((pw[k - 24] for k, cf in enumerate(numc.list()) if cf), Rm(0))
assert tr == mu
print('(9) power sums p_1..p_8 =', [pw[k] for k in range(1, 9)], '; Tr(c_0) = mu')
print('ALL CHECKS PASSED')
