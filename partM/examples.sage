# examples.sage -- Theorem M1 (f = G, b = p = 5, rhobar = sigma^2) on Example M:ex:M1.   Run in this folder: sage examples.sage
load('autoP.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('Example M:ex:M1', [1, 2, 1]), ('same class mod 5', [1, 2, -4])):
    an = analyse_P(rho)
    print(name, 'rho =', rho, ':', an.get('ok'), '(', an.get('why', ''), ')')
    print('   numerical check (not part of a proof): 5 does not divide H_n, n <= 30:', all(v == 0 for v in valuations(rho, 5, 0, 5, 30)))
