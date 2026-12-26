# Programs of "Nonvanishing of the Hankel determinants of Mahler products"

**Guo-Niu Han**, December 26, 2026

**Status: draft (December 2026).** The proofs of the paper have not yet been fully
checked by the author. The results, the proofs and these programs were first written
with the help of the AI assistant Claude (see the section "Use of AI" of the paper).

## The paper

G.-N. Han, *Nonvanishing of the Hankel determinants of Mahler products*, preprint,
2026, 277 pages (arXiv number to be added).

For an integer b ≥ 2 and ρ ∈ Z[x] with ρ(0) = 1, the paper studies the Hankel
determinants H_n of the Mahler product G(x) = ∏_{k≥0} ρ(x^{b^k}) and of the shifted
series (G−1)/x and xG, for b = 2, 3, 5, and proves that they do not vanish by laws
for a p-adic valuation of H_n. The paper is divided into Parts A–P (one per case)
and Part X (an odd prime base). Some proofs contain a finite exact computation made
by a program; this repository contains these programs and their outputs.

## How to run

All the programs are SageMath scripts (tested with SageMath 10.10). The computations
are exact: no floating point and no random choice is used in a proof. **Run each
program from its own folder**, for example

```
cd partE
sage certE4.sage
```

The programs of a folder `partX/` belong to Part X of the paper: a name such as
`autoG.sage` always refers to the program of the part in which it is cited (the
parts have their own, slightly different, versions). The script `run_all.sh` reruns
every program below that produces an output and writes it to `partX/out/<program>.out`
(about 25 minutes on 24 cores):

```
sh run_all.sh
```

## Files

`lib/` (shared):

| file | content |
|---|---|
| `lib/hfrac.sage` | Hankel continued fractions (H-fractions) and Hankel determinants over any field, by Theorem 2.1 of G.-N. Han, *Hankel continued fraction and its applications*, Adv. Math. 303 (2016). Loading it only defines functions. |
| `lib/check.sage` | the exact valuations ν_p(H_n) used by the numerical checks of the `examples.sage` programs (not part of any proof) |

In the table, *library* means that loading the file only defines functions; the
`examples.sage` program of the folder shows how to use them.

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
| | `examples.sage` | Theorem C2 on two examples of Part C | `sage examples.sage` | `out/examples.out` |
| `partE` | `certE3.sage` | the exact computations in the proof of Theorem E3 | `sage certE3.sage` | `out/certE3.out` |
| | `certE4.sage` | the finite transducer in the proof of Theorem E4, over Q(√3) | `sage certE4.sage` | `out/certE4.out` |
| | `certE6.sage` | the finite computation in the proof of Theorem E6, over F_3 | `sage certE6.sage` | `out/certE6.out` |
| `partG` | `cf3.sage`, `autoG.sage` | Theorems G1 and G4: continued fraction over F_3 (periodicity certificate) and the automaton modulo 9 (`analyse_G(rho)`) | library | |
| | `examples.sage` | Examples G4a, G4b | `sage examples.sage` | `out/examples.out` |
| `partH` | `cf3.sage`, `autoG.sage` | the method of Theorem G4 in Part H | library | |
| | `certH1.sage` | Theorem H1: the 24 classes modulo 9 of the search | `sage certH1.sage` | `out/certH1.out` |
| | `familyH.sage` | Theorem H2: the 108 classes modulo 9 of the family | `sage familyH.sage` | `out/familyH.out`, `out/familyH.json` |
| `partI` | `cf3.sage`, `autoG.sage` | Theorems I1, I2 (`analyse_G(rho, shift=-1)`) | library | |
| | `examples.sage` | Examples I:ex:deg3, I:ex:deg3b | `sage examples.sage` | `out/examples.out` |
| `partJ` | `cf3.sage`, `autoG.sage` | Theorem J1 (`analyse_G(rho, shift=-1, zero_at=(1,))`) | library | |
| | `examples.sage` | Example J:ex:deg3 | `sage examples.sage` | `out/examples.out` |
| `partK` | `cf3.sage`, `autoG.sage` | Theorems K1, K2 (`analyse_G(rho, shift=1, zero_at=(1,))`) | library | |
| | `tableK2.sage` | Corollary K:cor:deg4 (all classes modulo 9 of degree ≤ 4) | `sage tableK2.sage D=4 cpus=6` | `out/tableK2_4.txt`, `out/tableK2.out` |
| | `certK.sage` | Corollaries K:cor:L, K:cor:B and the check of `out/tableK2_4.txt` | `sage certK.sage` | `out/certK.out` |
| | `classK1.sage` | Remark "K1 is empty" (all ρ̄ of degree ≤ 9) | `sage classK1.sage D=9` | `out/classK1.out` |
| | `certL3.sage` | Section "What is not proved": for p = 29 the guessed transducer does not close (71 symbols for 1500 terms; the output ends with `NOT CERTIFIED`, as stated in the paper) | `sage certL3.sage p=29 rho=1,5,-3,-5,1` | `out/certL3.out` |
| | `checkL3.sage` | Section "What is not proved": test of the laws "H_n prime to p" of the search (numerical, not a proof) | `sage checkL3.sage NMAX=6000` | `out/checkL3.out` |
| | `examples.sage` | Corollaries K:cor:L, K:cor:deg4 | `sage examples.sage` | `out/examples.out` |
| `partM` | `autoP.sage` | Theorem M1 (b = p = 5, ρ̄ a square) | library | |
| | `certM3.sage` | the certificate in the proof of Theorem M3 (16 classes, finite transducer) | `sage certM3.sage` | `out/certM3.out` |
| | `checkL3.sage` | Section "What is not proved": test of the laws "H_n prime to p" (numerical, not a proof) | `sage checkL3.sage NMAX=6000` | `out/checkL3.out` |
| | `examples.sage` | Example M:ex:M1 | `sage examples.sage` | `out/examples.out` |
| `partO` | `autoP5.sage` | Theorems O1, O2 (`analyse_P(rho, shift=-1)`) | library | |
| | `certO.sage` | Proposition O:prop:per2 (256 polynomials; the law fails at n = 521 or 781) | `sage certO.sage` | `out/certO.out` |
| | `examples.sage` | Example O:ex:P and Proposition O:prop:per2 | `sage examples.sage` | `out/examples.out` |
| `partP` | `autoP5.sage` | Theorem P1 (`analyse_P(rho, shift=-1, zero_at=(1,))`) | library | |
| | `examples.sage` | the automaton of Theorem P1 on one polynomial | `sage examples.sage` | `out/examples.out` |

Data files: `partK/out/laws_L3.jsonl`, `partM/out/laws_L3.jsonl` (the laws "H_n prime
to p" found by the search, read by `checkL3.sage`) and `partO/out/laws_L1.jsonl` (the
256 polynomials of Proposition O:prop:per2, read by `certO.sage`).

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
  found. For a given ρ the decision is made by the functions of the libraries above.

## License and citation

The programs of this repository are released under the MIT License (see
[`LICENSE`](LICENSE)). The paper is not covered by this license: © 2026 Guo-Niu Han,
all rights reserved.

If you use the programs, please cite the paper: G.-N. Han, *Nonvanishing of the
Hankel determinants of Mahler products*, preprint, 2026.
