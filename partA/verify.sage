# verify.sage -- the finite verification of the table of the paper: for each class, hypothesis (H), injectivity of the P_c, Theta_c(rho_*) = 0,
# the certificate of the finite automaton, and the linear system  sum_i sigma_i M_{c,i} = 0 (sigma = tau + tau^*, 1 <= i <= 8) in reduced form.  Exact computation.
# Usage: PART=i/n sage verify.sage   (default 0/1 = all classes)
import os
load('../lib/hfrac.sage'); load('lifting.sage')
PART, NPART = [int(c) for c in os.environ.get('PART', '0/1').split('/')]
CL = [('A5a',[1,0,-1,-2],[]),('A5b',[1,2,1,0,2],[]),('A5c',[1,2,-1,2],[2,4,5,6]),('A5d',[1,0,1,0,2],[3,5]),
 ('A6a',[1,-1,-2],[]),('A6b',[1,0,0,2],[2,4]),('A6c',[1,2,2,2],[2,5]),
 ('A7a',[1,2,1,2],[]),('A7b',[1,0,-1,0,2],[2]),('A7c',[1,0,1,2],[6]),('A7d',[1,2,-1,0,2],[2,4,6]),('A7e',[1,2,1,0,0,0,2],[3,4]),
 ('A8a',[1,0,0,0,2],[1]),('A8b',[1,2,2,0,2],[2,5]),('A8c',[1,-1,2,2],[2,4]),
 ('A9a',[1,2,-1],[]),('A9b',[1,0,1,2,2],[1,2,3,4,5]),('A9c',[1,0,-1],[4,7]),('A9d',[1,2,1,2,2],[5,7]),
 ('A10a',[1,0,1,0,2,2],[]),('A10b',[1,2,-1,2,0,2],[2,3,4,7]),('A10c',[1,0,-1,2,0,2],[5,11]),('A10d',[1,2,1,0,2,2],[3,5,6,7,11]),
 ('A11a',[1,1,2,2],[]),('A11b',[1,1,2,0,2,2],[]),('A12a',[1,2,0,2],[4]),('A12b',[1,0,2,2],[5]),('A13a',[1,-1,-1,2,2],[2,3]),
 ('N1',[1,0,-1,0,0,2],[]),('N2',[1,2,2,0,2,0,2,0,2],[1]),
 ('new: 1+x+x^2',[1,1,1],None),('new: 1+x+2x^4',[1,1,0,0,2],None)]
IM = 8
def plus(rho, S):
    n = max([len(rho)] + [i + 1 for i in S]); L = list(rho) + [0] * (n - len(rho))
    return [L[i] + (4 if i in S else 0) for i in range(n)]
def system(D0, rho0, I):
    """matrix over F_2 of the equations sum_i sigma_i M_{c,i} = 0, with the right-hand side Theta_c(rho0) as last column."""
    H = D0['H']; col = []
    for i in range(1, I + 1):
        Di = certify(plus(rho0, [i]), H); col.append(Di['Theta'])
    rows = []
    for c in H.gaps:
        ent = [col[i][c] + D0['Theta'][c] for i in range(I)] + [D0['Theta'][c]]
        den = lcm([z.denominator() for z in ent]); nums = [Py(z * den) for z in ent]
        for d in range(max([z.degree() for z in nums] + [0]) + 1): rows.append([z[d] for z in nums])
    return matrix(F2, rows).echelon_form()
for nm, rho0, star in CL[PART::NPART]:
    D0 = certify(rho0); H = D0['H']
    if star is None:
        for I in (8, 12):
            M = system(D0, rho0, I)
            try: v = M[:, :I].solve_right(M.column(I)); star = [i + 1 for i in range(I) if v[i]]; break
            except ValueError: pass
    rs = plus(rho0, star); D = certify(rs, H)
    h = D['h']; Cb = red2(mahler(rs)[2][0]).numerator(); Pp = Px([F2(c) for c in H.q[0]])
    chk = H.k[-1] == 2 * h - 2 and H.a == D['r'] * H.Q[H.p - 1] and Pp == Cb * H.Q[H.p - 1]      # the relations (check) of the paper
    ok = chk and D['ok'] and all(D['inj'].values()) and all(v == 0 for v in D['Theta'].values())
    M = system(D0, rho0, IM)
    eqs = ['+'.join('s%d' % (i + 1) for i in range(IM) if row[i]) for row in M[:, :IM].echelon_form() if row != 0]
    cert, au = certificate(rs, H); ok = ok and cert      # second, independent certificate: the automaton (number of states, depth)
    print(nm, '| rho0', rho0, '| tau*', star, '| h', D['h'], 'p', H.p, 'k', H.k, 'U', [Px([F2(c) for c in u]) for u in H.U], 'T', H.T, 'a', H.a, 'E', H.E, 'gaps', H.gaps, 'd_c', [len(v) - 1 for v in D['alpha'].values()],
          'automata (states, depth)', au, '| VERIFIED' if ok else '| FAILED', '| exact dets n<=30:', numlaw(rs, 30), '\n     sigma-system (i<=8):', ' ; '.join(eqs), flush=True)
