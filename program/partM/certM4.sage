# certM4.sage -- the finite computation in the proof of Theorem M4 (Part M of the paper, Section M:sec:M4).   sage certM4.sage   (about 1 minute)
# For each class rhobar = 1 + c1 x + ... + c4 x^4 mod p below (the classes of the search with the law "H_n prime to p" and deg rhobar <= 4):
#   1. the letters L(n) = (u_n, v_{n-1}) of the block recurrence of Lemma M:lem:rec5 are computed over F_p (70000 terms, or 2*10^6 when the
#      5-kernel needs more), and a 5-automaton is guessed from them (least significant digit first);
#   2. the hypotheses (0)-(3) of Proposition M:prop:verif are checked on the automaton: the initial block, the block recurrence on the
#      finite closure C(tau_0), and v != 0 at every state reached by a word ending with a nonzero digit.
# Step 2 is the proof; step 1 only produces the candidate.  Functions in m4.sage.
# Not certified (no automaton found from 1.2*10^7 terms): mod 19 (8,18,8,1), (9,8,9,1), (10,8,10,1), (11,18,11,1);
#                                                         mod 29 (4,2,25,1), (10,27,10,1), (19,27,19,1), (25,2,4,1).
import time
load('m4.sage')

CLASSES = {      # p: list of (c1, c2, c3, c4) mod p.  p = 5: these 20 classes are squares, also proved by Theorem M1.
    3: [(1, 0, 2, 1), (2, 0, 1, 1)],
    5: [(0, 1, 0, 4), (0, 2, 0, 1), (0, 3, 0, 1), (0, 4, 0, 4), (1, 0, 3, 4), (1, 2, 4, 1), (1, 3, 2, 4), (1, 4, 0, 0), (2, 0, 4, 4), (2, 1, 0, 0), (2, 2, 1, 4), (2, 3, 2, 1), (3, 0, 1, 4), (3, 1, 0, 0), (3, 2, 4, 4), (3, 3, 3, 1), (4, 0, 2, 4), (4, 2, 1, 1), (4, 3, 3, 4), (4, 4, 0, 0)],
    7: [(3, 4, 4, 1), (4, 4, 3, 1)],
    11: [(1, 5, 0, 0), (1, 7, 5, 3), (2, 0, 10, 3), (2, 1, 6, 9), (2, 2, 1, 9), (2, 3, 0, 0), (2, 3, 3, 5), (2, 6, 7, 4), (2, 9, 0, 0), (3, 1, 0, 0), (3, 4, 0, 0), (3, 5, 1, 5), (3, 5, 8, 1), (3, 7, 3, 1), (3, 8, 3, 1), (4, 0, 3, 4), (4, 1, 0, 0), (4, 3, 4, 1), (4, 4, 4, 1), (4, 10, 1, 9), (5, 0, 5, 1), (5, 2, 6, 1), (5, 5, 7, 9), (5, 6, 9, 5), (5, 10, 10, 5), (6, 0, 6, 1), (6, 2, 5, 1), (6, 5, 4, 9), (6, 6, 2, 5), (6, 10, 1, 5), (7, 0, 8, 4), (7, 1, 0, 0), (7, 3, 7, 1), (7, 4, 7, 1), (7, 10, 10, 9), (8, 1, 0, 0), (8, 4, 0, 0), (8, 5, 3, 1), (8, 5, 10, 5), (8, 7, 8, 1), (8, 8, 8, 1), (9, 0, 1, 3), (9, 1, 5, 9), (9, 2, 10, 9), (9, 3, 0, 0), (9, 3, 8, 5), (9, 6, 4, 4), (9, 9, 0, 0), (10, 5, 0, 0), (10, 7, 6, 3)],
    13: [(1, 11, 8, 12), (5, 2, 12, 12), (8, 2, 1, 12), (12, 11, 5, 12)],
    17: [(3, 2, 7, 1), (5, 15, 11, 1), (6, 15, 12, 1), (7, 2, 3, 1), (10, 2, 14, 1), (11, 15, 5, 1), (12, 15, 6, 1), (14, 2, 10, 1)],
    19: [(2, 11, 2, 1), (4, 15, 4, 1), (5, 1, 0, 0), (5, 5, 5, 1), (5, 12, 5, 1), (8, 17, 10, 1), (9, 3, 9, 1), (9, 17, 11, 1), (10, 3, 10, 1), (10, 17, 8, 1), (11, 17, 9, 1), (14, 1, 0, 0), (14, 5, 14, 1), (14, 12, 14, 1), (15, 15, 15, 1), (17, 11, 17, 1)],
    23: [(6, 21, 16, 1), (7, 21, 17, 1), (16, 21, 6, 1), (17, 21, 7, 1)],
    29: [(2, 5, 27, 1), (2, 8, 27, 1), (2, 28, 0, 0), (3, 19, 22, 28), (3, 20, 7, 28), (3, 20, 22, 28), (4, 28, 4, 1), (5, 21, 5, 1), (5, 24, 5, 1), (6, 1, 0, 0), (6, 6, 6, 1), (7, 9, 3, 28), (7, 9, 26, 28), (7, 10, 26, 28), (8, 3, 20, 28), (8, 27, 20, 28), (9, 2, 21, 28), (9, 26, 21, 28), (10, 1, 19, 1), (19, 1, 10, 1), (20, 2, 8, 28), (20, 26, 8, 28), (21, 3, 9, 28), (21, 27, 9, 28), (22, 9, 3, 28), (22, 9, 26, 28), (22, 10, 3, 28), (23, 1, 0, 0), (23, 6, 23, 1), (24, 21, 24, 1), (24, 24, 24, 1), (25, 28, 25, 1), (26, 19, 7, 28), (26, 20, 7, 28), (26, 20, 22, 28), (27, 5, 2, 1), (27, 8, 2, 1), (27, 28, 0, 0)],
    31: [(1, 9, 25, 2), (1, 23, 8, 2), (1, 30, 10, 4), (4, 22, 30, 8), (6, 3, 6, 1), (6, 8, 0, 0), (6, 30, 28, 8), (7, 4, 0, 0), (7, 22, 7, 1), (8, 21, 8, 1), (9, 5, 9, 1), (10, 22, 5, 8), (10, 23, 10, 1), (21, 22, 26, 8), (21, 23, 21, 1), (22, 5, 22, 1), (23, 21, 23, 1), (24, 4, 0, 0), (24, 22, 24, 1), (25, 3, 25, 1), (25, 8, 0, 0), (25, 30, 3, 8), (27, 22, 1, 8), (30, 9, 6, 2), (30, 23, 23, 2), (30, 30, 21, 4)],
}

t0 = time.time()
total = 0
for p in sorted(CLASSES):
    st = []
    for c in CLASSES[p]:
        r = m4_certificate(p, c)
        assert not isinstance(r, str), (p, c, r)
        st.append(r[:2])
    total += len(CLASSES[p])
    print('p = %2d: %2d classes certified; states %d-%d, tuples %d-%d' % (
        p, len(st), min(a for a, b in st), max(a for a, b in st), min(b for a, b in st), max(b for a, b in st)), flush=True)

# Corollary M:cor:mod3: for rhobar = 1 + x + 2x^3 + x^4 mod 3, v_1 = 2 and v_n = 1 for n != 1.
# Pairs (state, flag), flag = 'e' (empty word), 't' (word 2 0...0), 'o' (other); a word of n >= 1 ends with a nonzero letter.
r = m4_certificate(3, (1, 0, 2, 1))
delta, out = r[2], r[3]
seen, stack, bad = {(0, 'e', False)}, [(0, 'e', False)], []
while stack:
    q, f, last_nz = stack.pop()
    if last_nz and out[q][1] != 1 and not (f == 't' and out[q] == (0, 2)):
        bad.append(q)
    for d in range(5):
        nf = 't' if (f == 'e' and d == 2) or (f == 't' and d == 0) else 'o'
        nx = (delta[q][d], nf, d != 0)
        if nx not in seen:
            seen.add(nx)
            stack.append(nx)
assert out[delta[0][2]] == (0, 2) and not bad, bad
print('mod 3, rhobar = 1 + x + 2x^3 + x^4: v_1 = 2, v_n = 1 for n != 1 (Corollary M:cor:mod3): OK')
print('ALL %d CLASSES CERTIFIED (%d with p != 5), %.0f s' % (total, total - len(CLASSES[5]), time.time() - t0))
