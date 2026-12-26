# certM3.sage -- the finite computation in the proof of Theorem M3 (Part M of the paper, Section M:sec:M3).   sage certM3.sage
# The 16 classes rhobar = B(c x), c in F_5^*, B in {B1, B2, B3, B4} (the classes found by the search of the paper).
# Over K = F_5:  uhat = sum_m a_m z^(-m-1) (coefficients of Gbar),  alpha = 1/uhat = [a_1, a_2, ...] (partial quotients in K[z]).
# From Gbar(x) = rhobar(x) Gbar(x)^5:   alpha = z^(d-4) alpha^5 / rho*(z),   rho*(z) = z^d rhobar(1/z),  d = deg rhobar.
# alpha^5 = [a_1^5, a_2^5, ...], and a_i = lam z + mu gives a_i^5 = lam z^5 + mu.
# STATE M = (A, B, C, D) in K[z]^4 (up to a scalar):  alpha_o = (A g + B)/(C g + D),  g = alpha_i^5  (o = output index, i = input index).
#   start: o = i = 1, M_0 = (z^(d-4), 0, 0, rho*).
#   consume a_i:  g = a_i^5 + 1/g',  M <- M [[a_i^5, 1], [1, 0]],  i <- i+1.
#   emit:  if C != 0, deg D != deg C + 5 and deg(AD - BC) - deg C - max(deg C + 5, deg D) < 0, then for EVERY g of degree exactly 5
#          alpha_o = A/C + (BC - AD)/(C(Cg + D)) has polynomial part A // C: a_o = A // C, M <- [[0, 1], [1, -a_o]] M, o <- o+1.
#   (The emission rule is valid when the current g = alpha_i^5 has degree 5, i.e. deg a_i = 1.)
# delta(s, a) = state after consuming a and emitting all it can, omega(s, a) = the emitted letters.
# CERTIFICATE, for each class:  a finite set P of pairs (state, letter) and a map phi on states (read off a run) with
#   (0) (M_0, a_1) in P and phi(M_0) = M_0;
#   (1) for (s, a) in P: omega(s, a) has exactly 5 letters, all of degree 1;
#   (2) for (s, a) in P, with w = omega(s, a) and t_0 = phi(s), t_{k+1} = delta(t_k, w_k): every (t_k, w_k) is in P (k = 0..4),
#       and t_5 = phi(delta(s, a)).
#   (base) a_1 = z - c_1 and H_2 = c_2 - c_1^2 != 0 in F_5, so deg a_1 = deg a_2 = 1.
# Then, by induction on i (s_i = state when a_i is consumed): (s_i, a_i) in P, s_{5i-4} = phi(s_i), a_{5i-4..5i} = omega(s_i, a_i),
# so every a_n has degree 1, and H_n(Gbar) != 0 for all n (Lemma M:lem:hank3).   Letters are pairs (lam, mu) for a = lam z + mu.
import json
F = GF(5); R.<z> = F[]

B1 = (1 + z)*(1 + z + z^2)^2                 # 1 + 3z + 3z^4 + z^5
B2 = R([1, 2, 2, 1, 3, 1])                   # (z + 4)(z^2 + 2z + 3)^2
B3 = (1 + z)^2*B1                            # (1 + z)^3 (1 + z + z^2)^2
B4 = (1 - z)^2*B2

def classes():
    cl = sorted(set(tuple(B(c*z).list()) for B in (B1, B2, B3, B4) for c in F if c != 0))
    assert len(cl) == 16 and all(not R(c).is_square() and R(c)[0] == 1 for c in cl)
    return [list(c) for c in cl]

def norm(M):
    g = gcd([e for e in M if e != 0]); M = [e // g for e in M]
    lc = [e for e in (M[2], M[3], M[0], M[1]) if e != 0][0].leading_coefficient()
    return tuple(e / lc for e in M)

def emit(M):
    A, B, C, D = M; out = []
    while C != 0 and not (D != 0 and D.degree() == C.degree() + 5):
        dden = max(C.degree() + 5, D.degree() if D != 0 else -1)
        if (A*D - B*C).degree() - C.degree() - dden >= 0:
            break
        a = A // C; out.append(a); A, B, C, D = C, D, A - a*C, B - a*D
    return norm((A, B, C, D)), out

def step(M, let):
    """(delta, omega) for a letter (lam, mu); omega as a list of polynomials."""
    lam, mu = let; b = lam*z^5 + mu; A, B, C, D = M
    return emit((A*b + B, A, C*b + D, C))

def letter(a):
    return (a[1], a[0]) if a.degree() == 1 else None

def M0(cls):
    rho = R(cls); d = rho.degree(); rs = R(list(reversed(rho.list())))
    return norm((z^(d - 4), R(0), R(0), rs))

def first_letter(cls, N=40):
    """a_1 = polynomial part of alpha = 1/uhat, from the power series Gbar."""
    P.<t> = PowerSeriesRing(F, default_prec=N)
    G = P(1).add_bigoh(N); k = 1
    while k < N:
        G *= P(cls)(t^k).add_bigoh(N); k *= 5
    L.<w> = LaurentSeriesRing(F, default_prec=N)
    al = 1/(w*L(G.list()) + O(w^N))
    return letter(R([al[0], al[-1]]))

def phi_table(cls, nin=4000):
    """Run the transducer on its own output; phi(s_i) = s_{5i-4} read off the run (checked to be a function)."""
    a1 = first_letter(cls); seq = []; st = []; M = M0(cls); i = 0
    while len(st) < 5*nin:
        inp = a1 if i == 0 else seq[i]
        st.append(M); M, out = step(M, inp); i += 1
        assert len(out) == 5 and all(letter(a) for a in out)
        seq += [letter(a) for a in out]
    assert seq[0] == a1
    phi = {}
    for i in range(nin):
        assert phi.setdefault(st[i], st[5*i]) == st[5*i]
    return a1, phi

def certify(cls):
    a1, phi = phi_table(cls)
    c1, c2 = F(cls[1]), F(cls[2])
    assert a1 == (1, -c1) and c2 - c1^2 != 0                     # base: deg a_1 = deg a_2 = 1
    s0 = M0(cls)
    assert phi[s0] == s0                                          # (0)
    P = {(s0, a1)}; todo = [(s0, a1)]
    while todo:
        s, a = todo.pop()
        ds, w = step(s, a)
        assert len(w) == 5 and all(letter(x) for x in w), ('(1) fails', s, a, w)
        assert s in phi and ds in phi, ('phi undefined', s, ds)
        t = phi[s]
        for x in w:
            pr = (t, letter(x))
            if pr not in P:
                P.add(pr); todo.append(pr)
            t, _ = step(t, letter(x))
        assert t == phi[ds], ('(2) fails', s, a)
    return len(P), len(set(s for s, _ in P))

total = 0
for c in classes():
    rho = R(c)
    nP, nS = certify(c)
    total += 1
    print('rho =', c, '=', rho.factor(), ':', nP, 'pairs,', nS, 'states: certificate OK', flush=True)
print(total, 'classes certified')
