# checkL3.sage -- tests again every law L3 ("H_n prime to p") of out/laws_L3.jsonl (the laws found by the search), for a much larger range: 2 <= n <= about NMAX/2,
# by the H-fraction of x G over F_p (one run gives all H_n mod p).   sage checkL3.sage NMAX=6000
# Reason: the search tests L3 only for n <= max(300, 30p); for rho = 1 + 3x - 2x^4 + x^5 and p = 7 the law fails at n = 301.
import os, sys, json
load('../lib/hfrac.sage')
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
NMAX = int(dict(a.split('=') for a in sys.argv[1:]).get('NMAX', 6000))
done = set()
for l in open(os.path.join(HERE, 'out', 'laws_L3.jsonl')):
    r = json.loads(l)
    if r['law'] != 'L3':
        continue
    p, rho = int(r['p']), [int(c) for c in r['rho']]
    key = (p, tuple(c % p for c in rho))
    if key in done:
        continue
    done.add(key)
    F = GF(p)
    R.<q> = PowerSeriesRing(F, default_prec=NMAX)
    G = R(1).add_bigoh(NMAX); k = 1
    rr = R(rho)
    while k < NMAX:
        G *= rr(q^k).add_bigoh(NMAX); k *= 3
    hf = h_fraction(q * G, NMAX - 6)
    s, S = 0, set()
    for h in hf:
        s += h[1] + 1
        S.add(s)
    bad = [n for n in range(2, s) if n not in S]
    print('p = %d, rho = %s: %s' % (p, rho, ('law FALSE: p | H_n for n = %s' % bad[:8]) if bad else 'p does not divide H_n for 2 <= n <= %d' % s), flush=True)
