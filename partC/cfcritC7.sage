# cfcritC7.sage -- Theorem C7b of Part C of the paper (Section 11) as an algorithm (functions only); used by methods.sage.
#   rho = 1 + x + 2^t kappa, t >= 2, kappa = kappa_0 + 2 tau, kappa_0 in {x^2, x + x^2 + x^3}:
#   v_2(H_n(f)) = t(n-1) + [n even] for all n >= 1  iff  R + eps y^2 = g + g^2 with g odd in y F_2[y],
#   R = y + y^3 + sum_i taubar_i y S_(i-2)(y),  S_(-1) = 1, S_0 = 0, S_(k+1) = y (S_k + S_(k-1)),  eps = [kappa_0 = x^2].

_K7 = PolynomialRing(GF(2), 'yC7'); _y7 = _K7.gen()

def _S7(k):
    a, b = _K7(1), _K7(0)                     # S_(-1), S_0
    if k == -1:
        return a
    for _ in range(k):
        a, b = b, _y7 * (b + a)
    return b

def analyse_C7(rho):
    """dict(applies, ok, t, kappa0, tau, R): Theorem C7b for rho (list of integers [1, c_1, ...])."""
    rho = [ZZ(c) for c in rho]
    if len(rho) < 2 or rho[1] % 2 == 0 or any(c % 2 for c in rho[2:]):
        return dict(applies=False)
    d = [rho[1] - 1] + rho[2:]                 # coefficients of x, x^2, ... in rho - 1 - x
    if not any(d):
        return dict(applies=False)
    t = min(c.valuation(2) for c in d if c)
    if t < 2:
        return dict(applies=False)
    kap = [c // 2 ** t for c in d]
    kb = [c % 2 for c in kap]
    while kb and kb[-1] == 0:
        kb.pop()
    if kb == [0, 1]:
        k0, eps = [0, 1], 1
    elif kb == [1, 1, 1]:
        k0, eps = [1, 1, 1], 0
    else:
        return dict(applies=False)
    tau = [(c - (k0[i] if i < len(k0) else 0)) // 2 for i, c in enumerate(kap)]
    R = _y7 + _y7 ** 3 + eps * _y7 ** 2 + sum((_y7 * _S7(i - 2) for i, c in enumerate(tau, 1) if c % 2), _K7(0))
    g = sum((R[m] * _y7 ** m for m in range(1, R.degree() + 1, 2)), _K7(0))
    return dict(applies=True, ok=(R == g + g ** 2), t=t, kappa0=k0, tau=tau, R=R)

def law_C7(rho, nmax):
    """[v_2(H_n(f)), n = 1..nmax] predicted by Theorem C7b, or None."""
    a = analyse_C7(rho)
    if not (a['applies'] and a['ok']):
        return None
    t = a['t']
    return [t * (n - 1) + (1 if n % 2 == 0 else 0) for n in range(1, nmax + 1)]
