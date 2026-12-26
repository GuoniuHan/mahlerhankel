# certK.sage -- certificate for the two corollaries of Section "Examples: Method L" of Part K of the paper (part of their proofs: keep it).  sage certK.sage
# For every class rho mod 9 listed below, runs the automaton of Theorem K2 (autoG.sage, shift = 1, zero_at = (1,)) and checks that it
# gives the law v_3(H_n(xG)) = [n is a gap] (n >= 2), with the gaps n = 1 mod 3 (cor:L) or n = 1 mod 6 (cor:B).
import os, sys, itertools
HERE = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(HERE, 'cf3.sage'))
load(os.path.join(HERE, 'autoG.sage'))


def check(rho, mod):
    an = analyse_G(rho, shift=1, zero_at=(1,))
    assert an['applies'] and an['ok'] is True, (rho, an)
    v = predicted_v3(an, 300, (1,))
    gaps = [n for n in range(2, 301) if v[n - 1] == 1]
    assert gaps == [n for n in range(2, 301) if n % mod == 1], (rho, gaps[:10])
    return an


# first corollary (cor:L): rho = 1 + c_1 x + c_2 x^2 + c_3 x^3 mod 9, c_1 = 0, c_2 = 1 mod 3, c_3 = 1, 4, 5, 8 mod 9 (36 classes)
n = 0
for c1, c2, c3 in itertools.product((0, 3, 6), (1, 4, 7), (1, 4, 5, 8)):
    an = check([1, c1, c2, c3], 3)
    n += 1
print('cor:L: %d classes mod 9, law v_3(H_n) = [n = 1 mod 3] (n >= 2): OK   (pre %s, per %s for 1 + x^2 + x^3)'
      % (n, check([1, 0, 1, 1], 3)['pre'], check([1, 0, 1, 1], 3)['per']))
# and the classes c_3 = 2, 7 mod 9 (rhobar the same): the automaton says no (some Lambda_j = 0 mod 9)
for c1, c2, c3 in itertools.product((0, 3, 6), (1, 4, 7), (2, 7)):
    an = analyse_G([1, c1, c2, c3], shift=1, zero_at=(1,))
    assert an['applies'] and an['ok'] is False, ([1, c1, c2, c3], an)
print('the 18 classes with c_3 = 2, 7 mod 9: law false: OK')

# second corollary (cor:B): rho = 1 + x^2 + 2x^3 + x^4 mod 9 (Theorem B of liftnc01)
an = check([1, 0, 1, 2, 1], 6)
print('cor:B: rho = 1 + x^2 + 2x^3 + x^4 mod 9, law v_3(H_n) = [n = 1 mod 6] (n >= 2): OK   (pre %s, per %s, %s states)'
      % (an['pre'], an['per'], an['states']))

# third corollary (cor:deg4): every class rho mod 9 of degree <= 4.  Reads out/tableK2_4.txt (written by tableK2.sage D=4, the automaton on all
# 5832 classes) and checks that the classes with the law are exactly those of the statement (eps = +-1):
#   (a) rho = 1 + x^2 + eps x^3 mod 3 (c_4 = 0 mod 3),   law iff eps c_3 + c_4 != 7 mod 9,          gaps n = 1 mod 3
#   (b) rho = 1 + x^2 + eps x^3 + x^4 mod 3,              law iff eps (c_1 + c_3) != 1 mod 9,        gaps n = 1 mod 6
#   (c) rho = 1 + eps x + x^2 - eps x^3 + x^4 mod 3,      law iff eps (c_1 - c_3) - c_4 != 7 mod 9,  gaps n = 1 mod 3
def law_deg4(c):
    c = [int(a) % 9 for a in c] + [0] * 5
    m3 = tuple(a % 3 for a in c[:5])
    for eps in (1, -1):
        e3 = eps % 3
        if m3 == (1, 0, 1, e3, 0):
            return (eps * c[3] + c[4]) % 9 != 7
        if m3 == (1, 0, 1, e3, 1):
            return (eps * (c[1] + c[3])) % 9 != 1
        if m3 == (1, e3, 1, (-eps) % 3, 1):
            return (eps * (c[1] - c[3]) - c[4]) % 9 != 7
    return False


good, tot, nsq = set(), 0, 0
for l in open(os.path.join(HERE, 'out', 'tableK2_4.txt')):
    if l.startswith('#'):
        continue
    parts = l.rstrip('\n').split(' | ')
    assert len(parts) == 5 and '/' in parts[3], l                  # every non-square rhobar of degree <= 4: K2 applies (no partial quotient >= 4)
    tot += int(parts[3].split('/')[1])
    for w in parts[4].split():
        good.add(tuple(int(a) for a in w.split(',')))
assert tot == 5832, tot
for cs in itertools.product(range(9), repeat=4):
    rho = [1] + list(cs)
    if rho_bar3(rho).is_square() or rho_bar3(rho).degree() < 1:
        nsq += 1
        continue
    t = list(rho)
    while len(t) > 1 and t[-1] == 0:
        t.pop()
    assert (tuple(t) in good) == law_deg4(rho), rho
print('cor:deg4: the %d classes mod 9 of degree <= 4 with the law are exactly (a), (b), (c) (%d classes with rhobar a square or 1 left out): OK'
      % (len(good), nsq))
