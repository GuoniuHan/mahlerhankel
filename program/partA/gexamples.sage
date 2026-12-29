# Checks condition (iii) of Theorem A51 for the 54 examples of Part A of the paper (section A51, Examples);
# it also tests the base laws numerically for n <= 48 (not part of any proof).
load('gmethod.sage')
P.<t> = ZZ[]
# name : (rho0, base tau*, [examples])
D = [
('A5a',1-t^2-2*t^3, 0, [1-t^2-2*t^3, 1+3*t^2+2*t^3]),
('A5b',1+2*t+t^2+2*t^4, 0, [1+2*t+t^2+2*t^4, 1-2*t+t^2+2*t^4]),
('A5c',1+2*t-t^2+2*t^3, t^2+t^4+t^5+t^6, [1+2*t-t^2+2*t^3+4*t^5, 1+2*t+3*t^2-2*t^3+4*t^5]),
('A5d',1+t^2+2*t^4, t^3+t^5, [1-3*t^2+2*t^4+4*t^5, 1+t^2+4*t^3+2*t^4+4*t^5]),
('A6a',1-t-2*t^2, 0, [1-t-2*t^2, 1+3*t+2*t^2]),
('A6b',1+2*t^3, t^2+t^4, [1+4*t+2*t^3+4*t^4, 1+4*t^2+2*t^3+4*t^4]),
('A6c',1+2*t+2*t^2+2*t^3, t^2+t^5, [1+2*t-2*t^2+2*t^3+4*t^5, 1-2*t+2*t^2+2*t^3+4*t^5]),
('A7a',1+2*t+t^2+2*t^3, 0, [1+2*t+t^2+2*t^3, 1+2*t-3*t^2+2*t^3+4*t^4]),
('A7b',1-t^2+2*t^4, t^2, [1+3*t^2+2*t^4, 1-t^2-2*t^4]),
('A7c',1+t^2+2*t^3, t^6, [1+t^2+2*t^3+4*t^6, 1+t^2+2*t^3+4*t^5+4*t^8]),
('A7d',1+2*t-t^2+2*t^4, t^2+t^4+t^6, [1+2*t-t^2+2*t^4+4*t^6, 1-2*t-t^2+2*t^4+4*t^6]),
('A8a',1+2*t^4, t, [1+4*t+2*t^4, 1+4*t^2+2*t^4]),
('A8b',1+2*t+2*t^2+2*t^4, t^2+t^5, [1+6*t+2*t^2+2*t^4+4*t^5, 1+2*t+6*t^2+2*t^4+4*t^5]),
('A8c',1-t+2*t^2+2*t^3, t^2+t^4, [1+3*t+2*t^2+2*t^3+4*t^4, 1+3*t+2*t^2+2*t^3+4*t^6+4*t^7]),
('A9a',1+2*t-t^2, 0, [1+2*t-t^2, 1-2*t+3*t^2]),
('A9b',1+t^2+2*t^3+2*t^4, t+t^2+t^3+t^4+t^5, [1+t^2+2*t^3+2*t^4+4*t^5, 1+t^2-2*t^3-2*t^4+4*t^5]),
('A9c',1-t^2, t^4+t^7, [1-t^2+4*t^3+4*t^7, 1-t^2+4*t^3+4*t^12]),
('A9d',1+2*t+t^2+2*t^3+2*t^4, t^5+t^7, [1+2*t+t^2+2*t^3+2*t^4+4*t^5+4*t^7, 1+2*t+t^2-2*t^3+2*t^4+4*t^7+4*t^8]),
('A10a',1+t^2+2*t^4+2*t^5, 0, [1+t^2+2*t^4+2*t^5, 1-3*t^2+2*t^4-2*t^5]),
('A10b',1+2*t-t^2+2*t^3+2*t^5, t^2+t^3+t^4+t^7, [1+2*t+3*t^2+2*t^3+2*t^5, 1+2*t-t^2+2*t^3+4*t^4+2*t^5]),
('A10c',1-t^2+2*t^3+2*t^5, t^5+t^11, [1+3*t^2+2*t^3+2*t^5+4*t^11, 1-t^2+2*t^3-2*t^5+4*t^11]),
('A10d',1+2*t+t^2+2*t^4+2*t^5, t^3+t^5+t^6+t^7+t^11, [1+2*t+5*t^2+2*t^4+2*t^5+4*t^11, 1+2*t+t^2-2*t^4+2*t^5+4*t^11]),
('A11a',1+t+2*t^2+2*t^3, 0, [1+t+2*t^2+2*t^3, 1+t-2*t^2-2*t^3]),
('A11b',1+t+2*t^2+2*t^4+2*t^5, 0, [1+t+2*t^2+2*t^4+2*t^5, 1+t-2*t^2-2*t^4-2*t^5]),
('A12a',1+2*t+2*t^3, t^4, [1-2*t-2*t^3+4*t^4, 1+2*t+2*t^3-4*t^4]),
('A12b',1+2*t^2+2*t^3, t^5, [1-2*t^2-2*t^3+4*t^5, 1+2*t^2+2*t^3-4*t^5]),
('A13a',1-t-t^2+2*t^3+2*t^4, t^2+t^3, [1-t+3*t^2-2*t^3+2*t^4, 1-t-t^2+2*t^3-2*t^4]),
]
NH = 48
def dets(rho, n):
    G = [ZZ(1)]+[0]*(2*n)
    k = 0
    while 2^k <= 2*n:
        f = [0]*(2*n+1)
        for i,c in enumerate(rho.list()):
            if i*2^k <= 2*n: f[i*2^k] = c
        G = [sum(f[j]*G[m-j] for j in range(m+1) if f[j]) for m in range(2*n+1)]
        k += 1
    return [matrix(ZZ, m, m, lambda i,j: G[i+j]).det() for m in range(1, n+1)]
for name, r0, ts, ex in D:
    ts = P(ts)
    X_ = theorem_G([ZZ(c) for c in r0.list()], N=500)
    H, h, gc = X_['H'], X_['h'], X_['gaps']
    gaps = set()
    for c in H.gaps:
        for i in range(60):
            for d in range(1, H.k[c]+1):
                gaps.add(H.s[c]+H.T*i+d)
    rs = r0+4*ts
    bad = [n for n,v in enumerate(dets(rs, NH), 1) if n >= h and (v == 0 or v.valuation(2) != n-h+(1 if n-h in gaps else 0))]
    res = []
    for rho in ex:
        assert all(c % 4 == 0 for c in (rho-r0).list()), (name, rho)
        tau = (rho-r0)//4
        s = [(a+b) % 2 for a,b in zip(tau.list()+[0]*20, ts.list()+[0]*20)]
        res.append(all(sum((g.M(i) for i in range(1,len(s)) if s[i]), Fy(0)) == 0 for g in gc))
    print(name, 'h', h, 'base law bad n:', bad, 'examples condiii:', res, flush=True)
