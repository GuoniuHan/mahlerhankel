# examples.sage -- Theorem K2 (f = xG, H_1 = 0, b = p = 3) on examples of Part K.   Run in this folder: sage examples.sage
load('cf3.sage'); load('autoG.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('Corollary K:cor:L', [1, 0, 1, 1]), ('Corollary K:cor:deg4 (c)', [1, 1, 1, -1, 1]), ('class (b), condition fails', [1, 0, 1, 1, 1])):
    an = analyse_G(rho, shift=1, zero_at=(1,))
    print(name, 'rho =', rho, ': law decided by the automaton:', an.get('ok'))
    if an.get('ok'):
        N = 30
        print('   numerical check (not part of a proof), 2 <= n <= %d:' % N, predicted_v3(an, N, zero_at=(1,))[1:] == valuations(rho, 3, 1, 3, N)[1:])
