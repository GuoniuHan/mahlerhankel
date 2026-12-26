# checkL3.sage -- tests again every law L3 ("H_n prime to p") of out/laws_L3.jsonl (the laws found by the search) for a much larger range, 1 <= n <= about NMAX/2,
# by the H-fraction of G over F_p (one run gives all H_n mod p), in parallel.   sage checkL3.sage NMAX=6000 cpus=7
# Reason (b = 3, case K): the search tests L3 only for n <= max(300, 30p), and such a law can fail later (7 | H_301 there).
# Output: out/checkL3.out, one json line per class (p, rho mod p): 'upto' = last n tested, 'first_bad' = the first n with p | H_n (None: the law holds).
import os, sys, json, multiprocessing
load('../lib/hfrac.sage')
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
opt = dict(a.split('=') for a in sys.argv[1:])
NMAX, CPUS = int(opt.get('NMAX', 6000)), int(opt.get('cpus', 7))
todo = {}
for l in open(os.path.join(HERE, 'out', 'laws_L3.jsonl')):
    r = json.loads(l)
    if r['law'] == 'L3':
        p, rho = int(r['p']), [int(c) for c in r['rho']]
        todo.setdefault((p, tuple(c % p for c in rho)), rho)


def job(item):
    (p, cls), rho = item
    R.<q> = PowerSeriesRing(GF(p), default_prec=NMAX)
    G = R(1).add_bigoh(NMAX); k = 1
    rr = R(rho)
    while k < NMAX:
        G *= rr(q^k).add_bigoh(NMAX); k *= 5
    hf = h_fraction(G, NMAX - 6)
    s, S = 0, {0}
    for h in hf:
        s += h[1] + 1
        S.add(s)
    bad = [n for n in range(1, s) if n not in S]
    return {'p': int(p), 'cls': [int(x) for x in cls], 'rho': rho, 'upto': int(s), 'first_bad': int(bad[0]) if bad else None}


print(len(todo), 'classes', flush=True)
with multiprocessing.get_context('fork').Pool(CPUS) as Pl:
    with open(os.path.join(HERE, 'out', 'checkL3.out'), 'w') as fh:
        for r in Pl.imap_unordered(job, list(todo.items()), chunksize=1):
            fh.write(json.dumps(r) + '\n'); fh.flush()
print('done', flush=True)
