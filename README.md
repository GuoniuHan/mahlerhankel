# Programs of "Nonvanishing of the Hankel determinants of Mahler products"

**Guo-Niu Han**, December 29, 2026

**Status: draft (December 2026).** The proofs of the paper have not yet been fully
checked by the author. The results, the proofs and these programs were first written
with the help of the AI assistant Claude (see the section "Use of AI" of the paper).

## The paper

G.-N. Han, *Nonvanishing of the Hankel determinants of Mahler products*, preprint,
[arXiv:2612.42464](https://arxiv.org/abs/2612.42464), 2026.

**The paper as a PDF file: [`mahlerhankel.pdf`](mahlerhankel.pdf)** (version of December 29,
2026, 283 pages). This repository follows this version; the first arXiv version (v1,
December 26, 2026, 277 pages) does not contain Theorems G5 and M4.

For an integer b ≥ 2 and ρ ∈ Z[x] with ρ(0) = 1, the paper studies the Hankel
determinants H_n of the Mahler product G(x) = ∏_{k≥0} ρ(x^{b^k}) and of the shifted
series (G−1)/x and xG, for b = 2, 3, 5, and proves that they do not vanish by laws
for a p-adic valuation of H_n. The paper is divided into Parts A–P (one per case)
and Part X (an odd prime base). Some proofs contain a finite exact computation made
by a program; this repository contains these programs and their outputs, and the
list of the open cases of the search.

## The search: searched, good, proved, open

| base | searched | good | proved | open | list of the open cases |
|---|---:|---:|---:|---:|---|
| b = 2 (6 cases) | 6384312 | 38566 | 31989 | 6577 | [`opencasesb2.txt`](opencasesb2.txt) |
| b = 3 (6 cases) | 6384312 | 131400 | 129724 | 1676 | [`opencasesb3.txt`](opencasesb3.txt) |
| b = 5 (6 cases) | 6384312 | 26630 | 22986 | 3644 | [`opencasesb5.txt`](opencasesb5.txt) |
| **total** | **19152936** | **196596** | **184699** | **11897** | |

* **Searched.** The same 1064052 polynomials ρ were tried in each of the 18 cases
  (three bases b, three series G, (G−1)/x, xG, and two conditions on the zeros of H_n).
  They have degree d ≤ 10; every ρ of degree d with all |coefficients| ≤ C is
  included, for

  | d | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|---|---|---|---|---|
  | C | 10 | 10 | 10 | 10 | 6 | 3 | 2 | 2 | 1 | 1 |

  except the polynomials ρ(x) = σ(x^m) with m ≥ 2, which are not tried.
* **Good.** The zeros of H_n are as required by the case for n ≤ 2000, and a law which
  implies this is observed (for example, ν_p(H_{n+T}) = ν_p(H_n) + c for 12 ≤ n ≤ 500).
  This is numerical evidence, not a proof.
* **Proved.** ρ satisfies the hypotheses of a theorem, so the condition holds for every n.
* **Open.** ρ is good, but no theorem applies: the condition is a conjecture for n > 2000.

The numbers are counted case by case: the same ρ may be counted in several cases.
Most polynomials with the required zeros for n ≤ 130 follow no law that the search can
see. They appear only in the column "zeros as required" below; they are not counted as
good, and nothing is claimed about them.

| case | b | series | condition | zeros as required, n ≤ 130 | good | proved | open |
|---|---|---|---|---:|---:|---:|---:|
| A | 2 | G | H_n ≠ 0 for all n ≥ 1 | 930933 | 19608 | 17453 | 2155 |
| B | 2 | G | H_n = 0 for exactly one n ≥ 1 | 106624 | 2 | 0 | 2 |
| C | 2 | (G−1)/x | H_n ≠ 0 for all n ≥ 1 | 872662 | 17508 | 13631 | 3877 |
| D | 2 | (G−1)/x | H_n = 0 for exactly one n ≥ 1 | 144796 | 36 | 2 | 34 |
| E | 2 | xG | H_n ≠ 0 for all n ≥ 2 | 987418 | 1411 | 903 | 508 |
| F | 2 | xG | H_n = 0 for exactly one n ≥ 2 | 59976 | 1 | 0 | 1 |
| G | 3 | G | H_n ≠ 0 for all n ≥ 1 | 946270 | 95888 | 95102 | 786 |
| H | 3 | G | H_n = 0 for exactly one n ≥ 1 | 86794 | 24 | 24 | 0 |
| I | 3 | (G−1)/x | H_n ≠ 0 for all n ≥ 1 | 840800 | 20632 | 20232 | 400 |
| J | 3 | (G−1)/x | H_n = 0 for exactly one n ≥ 1 | 169754 | 378 | 374 | 4 |
| K | 3 | xG | H_n ≠ 0 for all n ≥ 2 | 977352 | 14478 | 13992 | 486 |
| L | 3 | xG | H_n = 0 for exactly one n ≥ 2 | 69088 | 0 | 0 | 0 |
| M | 5 | G | H_n ≠ 0 for all n ≥ 1 | 926580 | 22408 | 19526 | 2882 |
| N | 5 | G | H_n = 0 for exactly one n ≥ 1 | 71964 | 0 | 0 | 0 |
| O | 5 | (G−1)/x | H_n ≠ 0 for all n ≥ 1 | 806988 | 4222 | 3460 | 762 |
| P | 5 | (G−1)/x | H_n = 0 for exactly one n ≥ 1 | 151824 | 0 | 0 | 0 |
| Q | 5 | xG | H_n ≠ 0 for all n ≥ 2 | 951130 | 0 | 0 | 0 |
| R | 5 | xG | H_n = 0 for exactly one n ≥ 2 | 12652 | 0 | 0 | 0 |

**More proved cases than in the first version of the paper.** The first arXiv version (v1)
has 175585 proved and 21011 open cases. The numbers above are those of
[`mahlerhankel.pdf`](mahlerhankel.pdf), which contains two more theorems: Theorem G5
(case G, 826 more cases) and Theorem M4 (case M, 8288 more cases). Their programs are
`program/partG/certG5.sage` and `program/partM/certM4.sage`.

### The open cases

The 11897 open cases are listed in three plain text files, one for each base:
[`opencasesb2.txt`](opencasesb2.txt) (6577), [`opencasesb3.txt`](opencasesb3.txt) (1676)
and [`opencasesb5.txt`](opencasesb5.txt) (3644). In each file the polynomials are grouped
by case and by observed law; the definitions are at the top of the file.

For 340 of them (2, 74 and 264) the observed law is known to fail for some larger n; it
is marked `[LAW FALSE]`. The condition on the zeros of H_n may still hold for these ρ.

## How to run

All the programs are SageMath scripts (tested with SageMath 10.10). The computations
are exact: no floating point and no random choice is used in a proof. **Run each
program from its own folder**, for example

```
cd program/partE
sage certE4.sage
```

All the programs are in the folder [`program/`](program). The programs of a folder
`program/partX/` belong to Part X of the paper: a name such as
`autoG.sage` always refers to the program of the part in which it is cited (the
parts have their own, slightly different, versions). The script `program/run_all.sh` reruns
every program below that produces an output and writes it to `program/partX/out/<program>.out`
(about 25 minutes on 24 cores):

```
sh program/run_all.sh
```

## Files

The paper: [`mahlerhankel.pdf`](mahlerhankel.pdf).

All the paths below are relative to the folder [`program/`](program).

`lib/` (shared):

| file | content |
|---|---|
| `lib/hfrac.sage` | Hankel continued fractions (H-fractions) and Hankel determinants over any field, by Theorem 2.1 of G.-N. Han, *Hankel continued fraction and its applications*, Adv. Math. 303 (2016). Loading it only defines functions. |

The programs kept here are those which belong to a proof: either they complete the proof
of a stated result by a finite exact computation, or (*library* in the table) they decide,
for a given ρ, whether the hypothesis of a theorem holds. Loading a library only defines
functions. Purely numerical tests are not included.

| folder | program | used in the paper for | how to run | output |
|---|---|---|---|---|
| `partA` | `gmethod.sage` | Theorem A51 as an algorithm: the data of a class, the base polynomials | library | |
| | `gexamples.sage` | condition (iii) of Theorem A51 for the examples of Section A51 | `sage gexamples.sage` | `out/gexamples.out` |
| | `lifting.sage` | Theorems A52a, A52b (the uniform base step) as an algorithm | library | |
| | `verify.sage` | the 30 base polynomials of the classes A5a–A13a, N1, N2 | `sage verify.sage` | `out/verify.out` |
| | `classify.sage` | the 256 classes modulo 4 of degree ≤ 6 | `sage classify.sage` | `out/classify.out` |
| | `stern.sage` | the class of 1+x+x² modulo 4 | `sage stern.sage` | `out/stern.out` |
| | `four.sage` | the classes A7f, A7g, A7h, A8d | `CLASS=A7f sage four.sage` (also A7g, A7h, A8d) | `out/four_*.out` |
| `partC` | `cfcrit.sage` | Theorem C2 (and Proposition C:prop:finite): the continued fraction over F_2[z] and the values D_j | library | |
| | `cfcritC4.sage`, `cfcritC5.sage`, `cfcritC7.sage` | Theorems C4a, C4b, C5, C7b (one graft) | library | |
| | `cfcritC6.sage`, `cfcritC8.sage` | Theorems C6, C8 (load `cfcrit.sage` first) | library | |
| `partE` | `certE3.sage` | the exact computations in the proof of Theorem E3 | `sage certE3.sage` | `out/certE3.out` |
| | `certE4.sage` | the finite transducer in the proof of Theorem E4, over Q(√3) | `sage certE4.sage` | `out/certE4.out` |
| | `certE6.sage` | the finite computation in the proof of Theorem E6, over F_3 | `sage certE6.sage` | `out/certE6.out` |
| `partG` | `cf3.sage`, `autoG.sage` | Theorems G1 and G4: continued fraction over F_3 (periodicity certificate) and the automaton modulo 9 (`analyse_G(rho)`) | library | |
| | `g5.sage` | Theorem G5 (primes p ≥ 5, ρ ≡ 1+ux+vx² mod p): the block recurrence over F_p and its finite closure check | library | |
| | `certG5.sage` | the certificate of Theorem G5 for the 22 classes (p, u, v) | `sage certG5.sage` | `out/certG5.out` |
| `partH` | `cf3.sage`, `autoG.sage` | the method of Theorem G4 in Part H | library | |
| | `certH1.sage` | Theorem H1: the 24 classes modulo 9 of the search | `sage certH1.sage` | `out/certH1.out` |
| | `familyH.sage` | Theorem H2: the 108 classes modulo 9 of the family | `sage familyH.sage` | `out/familyH.out`, `out/familyH.json` |
| `partI` | `cf3.sage`, `autoG.sage` | Theorems I1, I2 (`analyse_G(rho, shift=-1)`) | library | |
| `partJ` | `cf3.sage`, `autoG.sage` | Theorem J1 (`analyse_G(rho, shift=-1, zero_at=(1,))`) | library | |
| `partK` | `cf3.sage`, `autoG.sage` | Theorems K1, K2 (`analyse_G(rho, shift=1, zero_at=(1,))`) | library | |
| | `tableK2.sage` | Corollary K:cor:deg4 (all classes modulo 9 of degree ≤ 4) | `sage tableK2.sage D=4 cpus=6` | `out/tableK2_4.txt`, `out/tableK2.out` |
| | `certK.sage` | Corollaries K:cor:L, K:cor:B and the check of `out/tableK2_4.txt` | `sage certK.sage` | `out/certK.out` |
| | `classK1.sage` | Remark "K1 is empty" (all ρ̄ of degree ≤ 9) | `sage classK1.sage D=9` | `out/classK1.out` |
| `partM` | `autoP.sage` | Theorem M1 (b = p = 5, ρ̄ a square) | library | |
| | `certM3.sage` | the certificate in the proof of Theorem M3 (16 classes, finite transducer) | `sage certM3.sage` | `out/certM3.out` |
| | `m4.sage` | Theorem M4 (a prime p, deg(ρ mod p) ≤ 4): the block recurrence over F_p, the 5-automaton and its verification | library | |
| | `certM4.sage` | the certificate of Theorem M4 (170 classes, 150 of them with p ≠ 5) and Corollary M:cor:mod3 | `sage certM4.sage` | `out/certM4.out` |
| `partO` | `autoP5.sage` | Theorems O1, O2 (`analyse_P(rho, shift=-1)`) | library | |
| | `certO.sage` | Proposition O:prop:per2 (256 polynomials; the law fails at n = 521 or 781) | `sage certO.sage` | `out/certO.out` |
| `partP` | `autoP5.sage` | Theorem P1 (`analyse_P(rho, shift=-1, zero_at=(1,))`) | library | |

Lists of open cases (in the main folder): `opencasesb2.txt`, `opencasesb3.txt`, `opencasesb5.txt` (see above).

Data file: `partO/out/laws_L1.jsonl` (the 256 polynomials of Proposition O:prop:per2, read
by `certO.sage`).

The series: `shift = 0` is G, `shift = -1` is (G−1)/x, `shift = 1` is xG;
`zero_at=(1,)` declares the zero H_1 = 0 (Parts J, K and P).

## Programs cited in the paper but kept elsewhere

* `m2certificate.sage` (Part C, the classes of degree ≤ 8), `m4certificate.sage`
  (Parts G, I, K: the classes of small degree modulo 9, Proposition K:prop:delta) and
  `m5check.sage` (Part E, the rank conjecture) are the programs of three short papers
  extracted from the long one; they are in their own repositories:
  <https://github.com/GuoniuHan/m2cfmod4>, <https://github.com/GuoniuHan/m4mod9>,
  <https://github.com/GuoniuHan/m5sternclass>.
* Not included: the programs of the computer search (Section "The search and what is
  proved" of the introduction), which also applied the theorems to every polynomial
  found, and the program `opencases.sage` which wrote the three lists of open cases. For a given ρ the decision is made by the functions of the libraries above.

## License and citation

The programs of this repository are released under the MIT License (see
[`LICENSE`](LICENSE)). The paper (`mahlerhankel.pdf`) is not covered by this license: © 2026 Guo-Niu Han,
all rights reserved.

If you use the programs, please cite the paper: G.-N. Han, *Nonvanishing of the
Hankel determinants of Mahler products*, preprint, arXiv:2612.42464, 2026.
