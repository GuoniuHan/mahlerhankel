import os
load('../lib/hfrac.sage'); load('lifting.sage')
D0 = certify([1,1,1]); H = D0['H']; print(H.k, H.U, H.a, H.E, [len(v)-1 for v in D0['alpha'].values()], D0['inj'], 'Theta', D0['Theta'][1].factor())
I = 8
cols = [certify([1,1,1] + [0]*0 if i > 99 else [ (1 if j < 3 else 0) + (4 if j == i else 0) for j in range(max(3, i + 1))], H)['Theta'][1] + D0['Theta'][1] for i in range(1, I + 1)]
ent = cols + [D0['Theta'][1]]; den = lcm([z.denominator() for z in ent]); nums = [Py(z * den) for z in ent]
M = matrix(F2, [[z[d] for z in nums] for d in range(max(z.degree() for z in nums) + 1)]).echelon_form()
print([row for row in M if row != 0]); print(numlaw([1,1,1,0,0,0,4,4], 60))
