# examples.sage -- Theorems O1, O2 (f = (G-1)/x, b = p = 5, rhobar = sigma^2) on examples of Part O.   Run in this folder: sage examples.sage
load('autoP5.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, rho in (('Example O:ex:P (no gap)', [1, 2, 1]), ('Proposition O:prop:per2 (law false at n = 521)', [1, 5, -2, 5, 1])):
    an = analyse_P(rho, shift=-1)
    print(name, 'rho =', rho, ': law decided by the automaton:', an.get('ok'), '(', an.get('why', ''), ')')
