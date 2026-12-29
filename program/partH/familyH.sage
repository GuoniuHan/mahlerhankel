# familyH.sage -- PART OF THE PROOF of Theorem H2 (Part H of the paper): the whole family of case H modulo 9: rho = 1 + c3 x^3 + c4 x^4 + c5 x^5 + c6 x^6, c3 = 3, 6 mod 9, c4 = 1 mod 3, c5 = 0 mod 3, c6 = 1, 2 mod 3 (108 classes);
# the automaton with the zero at 2 for each class (depends only on rho mod 9 and deg rho = 6).
import itertools, multiprocessing, json
import os, sys
P = os.path.dirname(os.path.abspath(sys.argv[0]))
load(os.path.join(P, 'cf3.sage')); load(os.path.join(P, 'autoG.sage'))
classes = [(1, 0, 0, c3, c4, c5, c6) for c3 in (3, 6) for c4 in (1, 4, 7) for c5 in (0, 3, 6) for c6 in (1, 2, 4, 5, 7, 8)]
def job(rho):
    an = analyse_G(list(rho), zero_at=(2,))
    return rho, an.get('ok'), an.get('excused'), an.get('per'), an.get('why')
with multiprocessing.get_context("fork").Pool(int(os.cpu_count() or 4)) as Pl:
    R = Pl.map(job, classes, chunksize=int(1))
with open(P + '/out/familyH.json', 'w') as fh:
    json.dump([list(map(lambda x: x if not isinstance(x, tuple) else list(x), r)) for r in R], fh, default=int)
from collections import Counter
print(Counter((r[1], tuple(r[2] or []), tuple(r[3] or [])) for r in R))
print('failing classes:', [r[0] for r in R if r[1] is not True])
