# examples.sage -- Theorem P1 (f = (G-1)/x, c_1 = 0, b = p = 5, rhobar = sigma^2): the automaton on one polynomial.   Run in this folder: sage examples.sage
load('autoP5.sage')
rho = [1, 0, 2, 5, 1]          # rhobar = (1 + x^2)^2, c_1 = 0, c_2 = 2
an = analyse_P(rho, shift=-1, zero_at=(1,))
print('rho =', rho, ': law decided by the automaton:', an.get('ok'), '(', an.get('why', ''), ')')
