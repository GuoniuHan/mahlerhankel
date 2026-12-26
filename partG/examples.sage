# examples.sage -- Theorem G4 (f = G, b = p = 3) on the examples of Part G.   Run in this folder: sage examples.sage
load('cf3.sage'); load('autoG.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('Example G4a', [1, 1, -1, -1, 2, -2]), ('Example G4b', [1, 1, -2, 1, 1, -2]), ('open: some Lambda_j = 0 mod 9', [1, -2, 0, -7])):
    an = analyse_G(rho)
    print(name, 'rho =', rho, ': law decided by the automaton:', an.get('ok'), '(', an.get('why', ''), ')')
    if an.get('ok'):
        N = 30
        print('   numerical check (not part of a proof), n <= %d:' % N, predicted_v3(an, N) == valuations(rho, 3, 0, 3, N))
