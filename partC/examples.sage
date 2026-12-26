# examples.sage -- Theorem C2 (f = (G-1)/x, rho = 1 + 2^t sigma, b = p = 2) on examples of Part C.   Run in this folder: sage examples.sage
load('cfcrit.sage'); load('../lib/hfrac.sage'); load('../lib/check.sage')
for name, t, sigma in (('Example C:ex:C2a, rho = 1 + 2x + 2x^3', 1, [1, 0, 1]), ('rho = 1 + 4x + 2x^3 (Theorem C3)', 1, [2, 0, 1])):
    an = analyse(t, sigma)
    print(name, ': law decided:', an['ok'], ' max degree of the partial quotients:', an['maxdeg'])
    if an['ok']:
        rho = [1] + [2**t * s for s in sigma]; N = 30
        print('   numerical check (not part of a proof), n <= %d:' % N, predicted_law(t, sigma, N) == valuations(rho, 2, -1, 2, N))
