# cfcritC6.sage -- Theorem C6 of Part C of the paper (Theorem C2 as congruences on tau, sigma = sigbar + 2 tau).  Load after cfcrit.sage.  Defines functions only.
_CL6 = {}
def class_C6(sb, t1):
    """Data of the class sigbar (0/1 list, last entry 1) for [t = 1] = t1: dict(N, P, a, ord, gap0, C = [(c, q_c, R_c, e_c0, e_c1)]), or None if (P) or (O) fails."""
    key = (tuple(sb), bool(t1))
    if key in _CL6: return _CL6[key]
    cf = cf_of(sb); N = len(sb); P = cf.per; r = None          # ValueError if psi is a polynomial
    if cf.pre <= 2 and max(cf.degs()) <= 3:
        q = [Pz(1), cf.a(1)]; p = [Pz(0), Pz(1)]
        for j in range(2, 2 * P + 1):
            q.append(cf.a(j) * q[-1] + q[-2]); p.append(cf.a(j) * p[-1] + p[-2])
        M = identity_matrix(Pz, 2)
        for j in range(2, P + 2): M = matrix(Pz, 2, 2, [cf.a(j), 1, 1, 0]) * M
        a = M.trace()
        if a.valuation() >= N:
            D = lambda j: Dval(1 if t1 else 2, list(sb), _lowbits(q[j], N), _lowbits(p[j], N))
            C = [(c, q[c], q[c + P] + a * q[c], (1 + D(c)) % 2, (1 + D(c + P)) % 2) for c in range(1, P + 1) if cf.a(c + 1).degree() >= 2]
            r = dict(N=N, P=P, a=a, ord=a.valuation(), gap0=cf.a(1).degree() >= 2, C=C)
    _CL6[key] = r
    return r

def criterion_C6(t, sigma):
    """True/False: the conditions (a), (b) of Theorem C6;  None if its hypotheses (P), (O) fail."""
    sb = [s % 2 for s in sigma]
    tau = [((s - b) // 2) % 2 for s, b in zip(sigma, sb)]      # tau[i-1] = tau_i
    while sb and sb[-1] == 0: sb.pop()
    d = class_C6(sb, t == 1)
    if d is None: return None
    L = lambda F: sum(tau[2 * i] for i in F.exponents() if 2 * i < len(tau)) % 2
    if d['gap0'] and L(Pz(1)) != 1: return False
    am = Pz(1); m = 0
    while m == 0 or 2 * d['N'] * m + 1 <= len(tau):
        for c, qc, Rc, e0, e1 in d['C']:
            if L(am * qc) != (e0 if m == 0 else 0) or L(am * Rc) != (e1 if m == 0 else 0): return False
        am *= d['a']; m += 1
    return True
