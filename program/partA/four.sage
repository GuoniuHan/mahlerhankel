# Usage: CLASS=A7f sage four.sage
# four.sage -- the classes A7f, A7g, A7h, A8d: the linear conditions on sigma = tau + tau^*, 1 <= i <= 16, for the rho_0 and tau^* of Part A of the paper; both certificates; H_n modulo 2^k for n <= 40.
import os
load('../lib/hfrac.sage'); load('lifting.sage')
CL = {'A7f': ([1,0,-1,2,2,0,2], [3,7]), 'A7g': ([1,0,1,0,0,0,2], [2,5,7]), 'A7h': ([1,2,-1,2,2,0,2], [2,5]), 'A8d': ([1,1,0,0,2], [2,8,10])}
def plus(rho, S):
    n = max([len(rho)] + [i + 1 for i in S]); L = list(rho) + [0] * (n - len(rho))
    return [L[i] + (4 if i in S else 0) for i in range(n)]
nm = os.environ['CLASS']; rho0, star = CL[nm]; I = 16
rs = plus(rho0, star); D0 = certify(rs); H = D0['H']
col = [certify(plus(rs, [i]), H)['Theta'] for i in range(1, I + 1)]; rows = []
for c in H.gaps:
    ent = [col[i][c] + D0['Theta'][c] for i in range(I)]; den = lcm([z.denominator() for z in ent]); nums = [Py(z * den) for z in ent]
    for d in range(max([z.degree() for z in nums] + [0]) + 1): rows.append([z[d] for z in nums])
M = matrix(F2, rows).echelon_form()
print(nm, 'rho0', rho0, 'tau*', star, 'k', H.k, 'gaps', H.gaps, 'Theta=0:', all(v == 0 for v in D0['Theta'].values()), 'injective:', all(D0['inj'].values()), 'automaton:', certificate(rs, H), 'dets n<=40:', numlaw(rs, 40))
print('   equations', [[i + 1 for i in range(I) if row[i]] for row in M if row != 0])
