#!/usr/bin/env sage
"""
hfrac.sage  --  load-safe library (no auto-run): Hankel determinants and H-fractions.

Fast Hankel determinant / H-fraction engine via Theorem 2.1 of Han,
"Hankel continued fraction and its applications" (Adv. Math. 2016).

Uses a two-term Euclidean-style recurrence (no per-step series inversion):
state is a pair (Gi, Gj) of power series starting (1, F); each step extracts

        k = val(Gj) - val(Gi),   v = lc(Gj)/lc(Gi),   c = v*q^k,
        U = trunc(c * Gi / Gj),                 # = 1 - u_{j+1}(x)*x
        Gk = (U*Gj - c*Gi) / q^{k+delta},       delta = 2,
        (Gi, Gj) <- (Gj, Gk).

(v_j, k_j) at each step are exactly the H-fraction data of F.  Hankel dets:
        H_{s_j}(F) = (-1)^{eps_j} * prod_{i<j} v_i^{s_j - s_i},
        s_j = k_0+...+k_{j-1} + j,   eps_j = sum_{i<j} k_i(k_i+1)/2,
and H_n(F) = 0 for n not of the form s_j.  Only polynomial mults and
shifts by q^{k+delta} -- much faster than inversion-based variants.

USAGE (from a program in a folder partX/ of this repository):

    load('../lib/hfrac.sage')
    R.<q> = PowerSeriesRing(QQ, default_prec=2*n+10)
    F = ...                        # a power series in q (val 0 or known)
    hankel_det(F, n)               # H_n(F), exact (QQ)
    h_fraction(F, 2*n+2)           # list of (v_j, k_j, U_{j+1})

The ring generator plays the role of q.  For a shifted series use q^s * F.
This file only DEFINES functions -- loading it runs nothing.
"""

DELTA = 2          # the "+2" in the H-fraction exponent k_{j-1}+k_j+2


def h_fraction(F, deg, delta=DELTA):
    """H-fraction triples (v_j, k_j, U_{j+1}) up to working precision `deg`.

    F : element of PowerSeriesRing(QQ, 'x', default_prec=...).
    deg : working precision; each step consumes 2*k_j + delta.
    U_{j+1} = 1 - u_{j+1}(x)*x (truncated) is the Euclidean-step polynomial.
    """
    ring = F.parent()
    q = ring.gen()
    Gi, Gj = ring(1), F
    vkU = []
    di = Gi.valuation()
    ci = Gi.add_bigoh(di + 1)[di]
    while True:
        dj = Gj.valuation()
        cj = Gj.add_bigoh(dj + 1)[dj]
        k, v = dj - di, cj / ci
        c = v * q ** k
        gi = Gi.add_bigoh(dj + delta)
        gj = Gj.add_bigoh(k + dj + delta)
        U = (c * gi / gj).truncate()
        Gk = (U * Gj - Gi * c) / (q ** (k + delta))
        deg = deg - 2 * k - delta
        if deg < 0:
            break
        vkU.append((v, k, U))
        if deg == 0:
            break
        if Gk.is_zero():
            break
        di, ci, Gi, Gj = dj, cj, Gj, Gk
    return vkU


def hankel_det(F, n):
    """Compute H_n(F) via Theorem 2.1.  Returns 0 if n is not some s_j."""
    if n == 0:
        return QQ(1)
    deg = 2 * n + 2
    hfrac = h_fraction(F, deg)
    s_vals = [0]
    cum = 0
    for j in range(len(hfrac)):
        cum += hfrac[j][1]                # k_j
        s_vals.append(cum + (j + 1))
        if s_vals[-1] >= n:
            break
    if n not in s_vals:
        return QQ(0)
    j = s_vals.index(n)
    if j == 0:
        return QQ(1)
    eps = sum(hfrac[i][1] * (hfrac[i][1] + 1) // 2 for i in range(j))
    sign = (-1) ** eps
    prod = QQ(1)
    for i in range(j):
        v_i = hfrac[i][0]
        prod *= v_i ** (s_vals[j] - s_vals[i])
    return sign * prod
