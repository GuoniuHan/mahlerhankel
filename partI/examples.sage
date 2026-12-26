# examples.sage -- Theorem I2 (f = (G-1)/x, b = p = 3) on the examples of Part I.   Run in this folder: sage examples.sage
load('cf3.sage'); load('autoG.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('Example I:ex:deg3, law', [1, -3, -2, -2]), ('Example I:ex:deg3, outside the classes', [1, 3, 1, 1]), ('Example I:ex:deg3b', [1, -2, 1, 1, 0, 3])):
    an = analyse_G(rho, shift=-1)
    print(name, 'rho =', rho, ': law decided by the automaton:', an.get('ok'), an.get('excused', ''))
    if an.get('ok'):
        N = 30
        print('   numerical check (not part of a proof), 2 <= n <= %d:' % N, predicted_v3(an, N)[1:] == valuations(rho, 3, -1, 3, N)[1:])
