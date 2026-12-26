# certH1.sage -- the finite computation in the proof of Theorem H1 (Part H of the paper).   Run in this folder: sage certH1.sage   (about 10 minutes on 24 cores)
# rho = 1 + c3 x^3 + c4 x^4 + c5 x^5 + c6 x^6, c3 = +-3, c4 in {1, -2}, c5 in {0, +-3}, c6 = +-1: the 24 classes modulo 9 of the search.
# For each class: the continued fraction of u (Gbar = rhobar^(-1/2), rhobar = 1 + x^4 +- x^6) has deg a_1 = 1 and then a period of degrees
# (3,1,1,1,1,1,1,1,1,1,1,1,3,1) (total degree 18); the automaton of Theorem H:th:G4(iv), with the zero H_2 = 0, succeeds; the excused set E of
# Theorem H:th:G4(v) is contained in {2, 3}.  (H_2 = 0 and H_3 = -c3^2 are Lemma H:lem:H23.)  Every claim is an assert.
import itertools, multiprocessing, os
load('cf3.sage'); load('autoG.sage')
PER = [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1]
CLASSES = [[1, 0, 0, c3, c4, c5, c6] for c3, c4, c5, c6 in itertools.product((3, -3), (1, -2), (0, 3, -3), (1, -1))]
def job(rho):
    an = analyse_G(rho, zero_at=(2,))
    return rho, an
with multiprocessing.get_context("fork").Pool(int(min(24, os.cpu_count() or 4))) as Pl:
    RES = Pl.map(job, CLASSES, chunksize=int(1))
for rho, an in RES:
    pre, per = an.get('pre'), an.get('per')
    # the period may be found with another starting point: compare up to a rotation
    rot = per is not None and any(per == PER[i:] + PER[:i] for i in range(len(PER)))
    assert an.get('applies') and an.get('ok') is True, (rho, an)
    assert pre[:1] == [1] and rot and sum(per) == 18, (rho, pre, per)
    assert set(an.get('excused') or []) <= {2, 3}, (rho, an.get('excused'))
    print('rho =', rho, ': degrees', pre, '+ period', per, '; automaton states', an.get('states'), '; excused', an.get('excused'), flush=True)
assert len(RES) == 24
print('24 classes certified')
