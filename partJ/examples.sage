# examples.sage -- Theorem J1 (f = (G-1)/x, c_1 = 0, H_1 = 0, b = p = 3) on Example J:ex:deg3.   Run in this folder: sage examples.sage
load('cf3.sage'); load('autoG.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('c_3 = 1 (law)', [1, 0, 1, 1]), ('c_3 = 4 (law)', [1, 0, 1, 4]), ('c_3 = 2 (no law)', [1, 0, 1, 2])):
    an = analyse_G(rho, shift=-1, zero_at=(1,))
    print(name, 'rho =', rho, ': law decided by the automaton:', an.get('ok'))
    if an.get('ok'):
        N = 30
        print('   numerical check (not part of a proof), 2 <= n <= %d:' % N, predicted_v3(an, N, zero_at=(1,))[1:] == valuations(rho, 3, -1, 3, N)[1:])
