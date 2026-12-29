# tableK2.sage -- Theorem K2 (Part K of the paper) on EVERY class rho mod 9 with deg(rho mod 9) <= D: does the law v_3(H_n(xG)) = [n is a gap] (n >= 2) hold?
# Part of the proof of the corollary "degree <= 4" of Part K of the paper: keep it.     sage tableK2.sage D=4 cpus=6
# Output: out/tableK2_D.txt, one line per class rho mod 3 (rhobar, not a square, deg <= D): the degrees of the partial quotients, then the classes mod 9 with the law.
import os, sys, itertools, multiprocessing, time
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'cf3.sage'))
load(os.path.join(HERE, 'autoG.sage'))
args = dict(a.split('=') for a in sys.argv[1:])
D, CPUS = int(args.get('D', 4)), int(args.get('cpus', 6))


def trim(r):
    r = list(r)
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def job(rho):
    an = analyse_G(rho, shift=1, zero_at=(1,))
    return tuple(rho), an.get('applies'), an.get('ok'), an.get('pre'), an.get('per'), an.get('why')


bars = []
for d in range(1, D + 1):
    for cs in itertools.product(range(3), repeat=d):
        if cs[-1] == 0:
            continue
        rb = [1] + list(cs)
        qp = quad_period(rho_bar3(rb), 1)
        if qp is None:
            continue
        bars.append((rb, qp))
todo = []
for rb, qp in bars:
    if max(qp['pre'][1:] + qp['per']) > 3:
        continue
    for ts in itertools.product(range(3), repeat=D):
        rho = trim([1] + [(rb[i] if i < len(rb) else 0) + 3 * ts[i - 1] for i in range(1, D + 1)])
        todo.append(rho)
t0 = time.time()
res = {}
with multiprocessing.get_context('fork').Pool(CPUS) as P:
    for r in P.imap_unordered(job, todo, chunksize=4):
        res[r[0]] = r
out = open(os.path.join(HERE, 'out', 'tableK2_%d.txt' % D), 'w')
out.write('# tableK2.sage D=%d: rho mod 9 of degree <= %d, f = xG.  rhobar | degrees of the partial quotients (pre | per) | number of classes mod 9 with the law / lifts | the classes with the law\n' % (D, D))
tot = good = 0
for rb, qp in bars:
    degs = '%s | %s' % (qp['pre'], qp['per'])
    if max(qp['pre'][1:] + qp['per']) > 3:
        out.write('%s | %s | a partial quotient of degree >= 4: K2 does not apply\n' % (rb, degs))
        continue
    lifts = [tuple(trim([1] + [(rb[i] if i < len(rb) else 0) + 3 * ts[i - 1] for i in range(1, D + 1)])) for ts in itertools.product(range(3), repeat=D)]
    for l in lifts:
        assert res[l][1] is True and res[l][2] in (True, False), res[l]
    ok = [l for l in lifts if res[l][2] is True]
    tot += len(lifts)
    good += len(ok)
    out.write('%s | %s | %d / %d | %s\n' % (rb, degs, len(ok), len(lifts), ' '.join(','.join(str(c) for c in l) for l in ok)))
out.write('# total: %d of %d classes mod 9 with the law; %d s\n' % (good, tot, time.time() - t0))
out.close()
print('total: %d of %d classes mod 9 with the law; %d s' % (good, tot, time.time() - t0))
