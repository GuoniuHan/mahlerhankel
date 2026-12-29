# certG5.sage -- certificate of Theorem G5 (Part G of the paper) for the 22 classes (p, u, v) of the search.
# Run in this folder: sage certG5.sage   (a few seconds; prints, for each class, the number of blocks and the values of beta)
load('g5.sage')
CLASSES = {7: [(2, 0), (3, 0), (4, 0), (5, 0), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (6, 2), (2, 6), (5, 6), (3, 4), (4, 4)],
           11: [(2, 10), (5, 10), (6, 10), (9, 10)], 13: [(4, 1), (9, 1)], 31: [(6, 0), (25, 0)]}
ok = True
for p in sorted(CLASSES):
    for (u, v) in CLASSES[p]:
        r = g5_certificate(p, u, v)
        if r is None:
            ok = False
            print('p = %2d, (u, v) = (%2d, %2d): FAILED' % (p, u, v))
            continue
        Blocks, Phi, B0, B1, B2 = r
        betas = sorted(set(int(x[1]) for B in [B0] + list(Blocks) for x in B))
        print('p = %2d, (u, v) = (%2d, %2d): %d blocks, beta_i in %s' % (p, u, v, len(Blocks), betas))
print('ALL 22 CLASSES CERTIFIED' if ok else 'SOME CLASS FAILED')
