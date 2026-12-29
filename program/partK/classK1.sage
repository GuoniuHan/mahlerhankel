# classK1.sage -- Remark "K1 is empty" of Part K of the paper: for every rhobar in F_3[x], rhobar(0) = 1, 1 <= deg <= D, not a square, the degrees of the
# partial quotients of u = sum fbar_m z^(-m-1), f = x G (quad_period(rhobar, 1), exact).  Counts: 'P' = all of degree 1 but the first (Theorem K1),
# 'auto' = some of degree 2 or 3 besides the first, none >= 4 (Theorem K2 may apply), '>=4' = some of degree >= 4.   sage classK1.sage D=9  (about 10 min)
import os, sys, itertools, collections
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'cf3.sage'))
D = int(dict(a.split('=') for a in sys.argv[1:]).get('D', 9))
cnt = collections.Counter()
K1 = []
for d in range(1, D + 1):
    for cs in itertools.product(range(3), repeat=d):
        if cs[-1] == 0:
            continue
        qp = quad_period(rho_bar3([1] + list(cs)), 1)
        if qp is None:
            cnt[(d, 'square')] += 1
            continue
        degs = qp['pre'] + qp['per']
        assert degs[0] == 2, (cs, degs)
        m = max(degs[1:])
        cnt[(d, 'P' if m == 1 else ('auto' if m <= 3 else '>=4'))] += 1
        if m == 1:
            K1.append(cs)
for k in sorted(cnt):
    print(k, cnt[k])
print('classes with the hypothesis of K1:', K1)
