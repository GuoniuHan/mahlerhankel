# g5.sage -- Theorem G5 (Part G of the paper): a prime p >= 5 and rho = 1 + u x + v x^2 modulo p.  Defines functions only.
# Badziahin's recurrence [Bad19, Thms 2-3] (= Theorem B2 of [BE22]) for the J-fraction g = K beta_i/(z + alpha_i) of z^{-1} G(z^{-1}):
#   B_0 = (alpha_i, beta_i)_{i=1,2,3}:  alpha_1 = -u, alpha_2 = u(2v-1-u^2)/(v-u^2), alpha_3 = -u(v-1)/(v-u^2),
#                                       beta_1 = 1, beta_2 = u^2-v, beta_3 = (u^2+u^4+v^3-3u^2v)/(v-u^2)^2;
#   for K >= 0, B_{K+1} = (terms 3K+4, 3K+5, 3K+6) = step(term K+2, tail(B_K)), tail = (terms 3K+2, 3K+3):
#   alpha_{3K+4} = -u, beta_{3K+4} = beta_{K+2}/(beta_{3K+3} beta_{3K+2}), beta_{3K+5} = u^2-v-beta_{3K+4},
#   alpha_{3K+5} = u - (alpha_{K+2} + uv - alpha_{3K+2} beta_{3K+4})/beta_{3K+5}, alpha_{3K+6} = u - alpha_{3K+5}, beta_{3K+6} = v - alpha_{3K+5} alpha_{3K+6}.
# Certificate (all over F_p): tau = tail(B_2); the set Blocks is the closure of {B_1, B_2} under
#   Phi(B) = (C_0, C_1, C_2), C_0 = step(B[0], tau), C_1 = step(B[1], tail C_0), C_2 = step(B[2], tail C_1),
# and it is required that tail(C_2) = tau and that no beta is 0 (and no division by 0).  Then, by induction on k >= 1,
# (B_{3k}, B_{3k+1}, B_{3k+2}) = Phi(B_k) and tail(B_{3k+2}) = tau, so every B_k (k >= 1) lies in Blocks and every beta_i is a unit.


def g5_certificate(p, u, v):
    """None if the certificate fails; else (Blocks, Phi, B0, B1, B2) over GF(p)."""
    F = GF(p)
    u, v = F(u), F(v)
    if v == u ** 2:
        return None

    def step(t, s):
        (ta, tb), (s2, s3) = t, s
        if s2[1] == 0 or s3[1] == 0:
            raise ZeroDivisionError
        b4 = tb / (s3[1] * s2[1])
        b5 = u ** 2 - v - b4
        if b5 == 0:
            raise ZeroDivisionError
        a5 = u - (ta + u * v - s2[0] * b4) / b5
        a6 = u - a5
        B = ((-u, b4), (a5, b5), (a6, v - a5 * a6))
        if any(x[1] == 0 for x in B):
            raise ZeroDivisionError
        return B
    B0 = ((-u, F(1)), (u * (2 * v - 1 - u ** 2) / (v - u ** 2), u ** 2 - v),
          (-u * (v - 1) / (v - u ** 2), (u ** 2 + u ** 4 + v ** 3 - 3 * u ** 2 * v) / (v - u ** 2) ** 2))
    if any(x[1] == 0 for x in B0):
        return None
    try:
        B1 = step(B0[1], B0[1:])
        B2 = step(B0[2], B1[1:])
        tau = B2[1:]
        Blocks, todo, Phi = set(), [B1, B2], {}
        while todo:
            B = todo.pop()
            if B in Blocks:
                continue
            Blocks.add(B)
            C0 = step(B[0], tau)
            C1 = step(B[1], C0[1:])
            C2 = step(B[2], C1[1:])
            if C2[1:] != tau:
                return None
            Phi[B] = (C0, C1, C2)
            todo += [C0, C1, C2]
    except ZeroDivisionError:
        return None
    return Blocks, Phi, B0, B1, B2


_G5_CACHE = {}


def hyp_G5(rho, p):
    """True iff Theorem G5 gives 'p does not divide H_n(G) for every n >= 1': p >= 5, rho = 1 + u x + v x^2 mod p, certificate OK."""
    p = int(p)
    if p < 5 or not is_prime(p):
        return False
    c = [int(a) % p for a in rho] + [0, 0]
    if any(c[3:]):
        return False
    key = (p, c[1], c[2])
    if key not in _G5_CACHE:
        _G5_CACHE[key] = g5_certificate(p, c[1], c[2]) is not None
    return _G5_CACHE[key]
