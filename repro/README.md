Copyright (c) 2026 Keven Crick (kevencrick@icloud.com, ORCID 0009-0005-1705-5205) · SPDX-License-Identifier: Apache-2.0

# Complementary shells and Schrijver's three-point bound for binary codes: exact certificates

A(n, d) is the largest size of a binary code of length n and minimum distance d. Linear and semidefinite programs give upper bounds for it. The certificates in this folder compare such programs with each other, in exact integer and rational arithmetic:

* **A hierarchy of linear programs.** Each level adds conditions on the *complementary shells*, the words near the complement of a codeword. On explicit lengths for distances 8 to 18 every level is strictly stronger than the one before. One of the rows, *radius two*, helps at every even distance from 10 to 20.
* **R, the program with every shift and every rounding.** At distance 8 it is solved exactly, and compared with the best earlier level.
* **R against S, Schrijver's three-point program.** Neither is stronger. R is smaller on a family of lengths, certified up to distance 30, and S is smaller at (18, 8) and (25, 8).
* **R and S together, with one common distance distribution.** At (25, 8) and (26, 8) the bound is smaller than each of the two, also after rounding down: by 4 at (25, 8), where S is the smaller one, and by 25 at (26, 8), where R is.

| Upper bound, rounded down | A(25, 8) | A(26, 8) | how |
|---|--:|--:|---|
| even Delsarte program | 6,474 | 10,435 | exact optimum, here |
| R | 5,558 | 9,674 | exact optimum, here |
| S, three-point program of Schrijver (2005) | 5,477 | 9,697 | exact bracket, here |
| **R and S together** | **5,473** | **9,649** | exact bracket, here |
| linear program of Mounits, Etzion and Litsyn (2002) | 5,557 | 9,672 | bounds for constant-weight codes from tables |
| S with more rows, Kim and Toàn (2013) | 5,465 | 9,649 | bounds for constant-weight codes from tables, floating point |
| four-point program of Gijswijt, Mittelmann and Schrijver (2012) | 5,421 | 9,275 | the best published upper bounds |

*Here* means certified in this folder: an exact optimum, or an exact bracket, where a rational feasible point and a rational dual solution round down to the same integer. The last three rows are quoted from the papers and are not checked here.

**Scope.** Every statement here compares upper bounds with each other. **None is a new bound for A(n, d), and no record is claimed.** The published bounds in the last row come from a program with four points and are much smaller than all values here; the largest known codes have 4,096 and 4,224 words. Kim and Toàn (2013) already went below S at both lengths: they added to S bounds for doubly-constant-weight codes, taken from tables, and the inequalities of Mounits, Etzion and Litsyn, and solved the program in floating point. R and S together uses no tables and has exact certificates; it is 8 above their value at (25, 8) and equal to it at (26, 8). The linear program of Mounits, Etzion and Litsyn, with bounds for constant-weight codes from tables, is 1 and 2 below R.

**Contribution** (four categories). `Original Discovery`: the multi-level hierarchy of complementary-shell programs from distance 8 on, the program R with its closed formula at distance 8 and its exceptional family, the incidence rows beyond the last level, the comparison of R and S in both directions, and the program with R and S together, certified without tables. A search of the literature on 2026-12-28 found none of them elsewhere. `Formalization`: 35 elementary lemmas in Lean 4. `Independent Verification`: the certificates are checked in exact arithmetic on x86_64 and aarch64, and the headline numbers are read again by a program that shares no code with the verifiers. `Rediscovery + Extension`: does not apply to these results, but they build on older work: rows for the shells near the complement of a codeword and for holes go back to Best (1980) and to Mounits, Etzion and Litsyn (2002), and Kim and Toàn (2013) went below S with tables (see Scope). **Compounding leverage:** the shift-by-shift checker for radial programs, the exact checker for the three-point program and the certificate formats work for other lengths, distances and extra rows.

## How to check

Python 3.12 or later with its standard library. It was tested on Linux; nothing depends on it. From inside this folder:

```
sha256sum --strict -c SHA256SUMS                       # on macOS: shasum -a 256 -c SHA256SUMS
python3 -I -B verify_all.py                            # fast check
python3 -B verify.py                                   # the same, with the long search of stage 4 in one process
python3 -B verify.py --with-lean                       # and all proofs, with Lean 4.37.0 on PATH
python3 -B verify.py --with-lean --toolchain DIR       # the same with the toolchain in DIR, which has bin/lean
```

Nothing is downloaded and nothing is written here, so the folder may be read-only. With `elan`, Lean 4.37.0 has to be installed already (`elan toolchain install leanprover/lean4:v4.37.0`, once, with a network). The proofs need about 2 GB of memory for each of five packages, which are checked at the same time; `--jobs 1` checks them one after the other. The fast check uses about a minute and a half of processor time, spread over the cores. The complete check with all proofs took 5 minutes on an Intel Xeon E5-1650 v4 with 12 threads that was busy with other work. What the programs check is written at the top of `verify_all.py` and `verify.py`; in short:

* the five verifiers print exactly what they printed in the recorded runs on both architectures, and the certificates of stages 1 to 4 are computed again, byte for byte the same;
* the headline numbers are read a second time, without code of the stages;
* with Lean: every package builds without warnings, the axioms of every theorem are as recorded, a false variant of one statement for each package is refused, `leanchecker -v --fresh` checks every declaration again, Init included, and `nanoda`, a second kernel, checks the theorems if it is installed;
* damaged certificates, lists of hashes, Lean files and receipts are refused, each for the right reason.

To run one verifier by hand: `cd stages/05_shell_intersection_sdp` and `python3 -IBSO verify.py`. Without `-B` Python writes `__pycache__` folders, and then SHA256SUMS no longer matches.

## The five stages

Throughout, d = 2m + 2, V = 2^(n-1), and *relative gain* means the drop of the optimum divided by the optimum before.

**1. One more row for every even distance from 10** (`stages/01_even_shell_lift`). At the complement of a codeword, the row *radius two* takes into account that a word at distance 2 excludes others. For each even d from 10 on there is a set of lengths of positive density where the program with this row is smaller by at least m! V / (8 n^(m+3/2)), rounded down. This is proved in the paper. The certificates show 8 exact cases for d = 10 to 20 with a gap of 2.9 to 19.0 times this bound; 2 of them, n = 195,498 and 1,393,162, lie in the phase box of the theorem. At distance 8 and n = 50 the four programs before and after give 25,402,712,554, 25,402,712,554, 25,391,021,637 and 25,206,607,496.

**2. A hierarchy of shells** (`stages/02_multilevel_hierarchy`). After radius two come a residual triple and then full charges of further shells, up to level m + 1 (level 5 at distance 8). Optimal solutions with matching dual prices show every step strictly smaller, also after rounding down:

| distance | length | levels | strictly smaller at |
|--:|--:|--:|---|
| 8 | 21,334,202 | 5 | every level |
| 10 | 117,422,978 | 5 | every level |
| 12 | 35,808,430 | 6 | every level |
| 14 | 692,769,418 | 7 | every level |
| 16 | 645,254,654 | 8 | every level |
| 18 | 34,107,461,692,558 | 9 | every level |
| 8 | 21,335,522 | 5 | levels 1 to 2, then equal |
| 18 | 34,107,461,692,558 | 9 | levels 1 to 8, then equal |

The last two are controls: a family in a phase with slack, and distance 18 when the charges after level 5 count only the blocked marks.

**3. The ceiling, and rows beyond it** (`stages/03_shell_ceiling`). *R* takes every shift of the center and rounds down at every step of the counting. At distance 8 its optimum is certified at 30 lengths n = 4c + 2, one for each residue of c modulo 15 in each of two phase windows, with all 125,010 shifts. In the active window it is smaller than the best earlier row in 11 classes and equal in 4 (c = 3, 8, 13 and 14 mod 15); in the slack window it is equal in all 15. Where the hierarchy seems to end, three kinds of incidence rows still help:

| distance | length | row, from | relative gain |
|--:|--:|---|---|
| 10 | 117,422,978 | incidences on pairs of points | n^(-4.274) |
| 12 | 35,808,430 | all incidences at one center | n^(-5.02) |
| 14 | 692,769,418 | all incidences at one center | n^(-5.937) |
| 14 | 63,025,104,711,070 | incidences on overlapping marks | n^(-2.506) |
| 18 | 34,107,461,692,558 | all incidences at one center | n^(-7.842) |

**4. Neither program is stronger** (`stages/04_two_way_incomparability`).

* *R smaller:* for n = 3p + r and d = 2p with p ≥ 5 and 0 ≤ r ≤ p/4, R = 4 and S = 4p/(p - r), so R is smaller exactly when r ≥ 1. The certificates cover 36 points up to d = 30: 23 with p ≥ 5 and r ≥ 1, where R is smaller; 11 with p ≥ 5 and r = 0, where both are 4; and the two points of distance 8, (12, 8), where both are 4, and (13, 8), where both are 16/3 while an unrestricted configuration program gives 4. On this strip the distance grows with the length, d = 2p, about 2n/3. Which of R and S is smaller for all large lengths at a fixed distance is open.
* *S smaller:* at (18, 8), R = 896/11, which is also the optimum of the even Delsarte program, and S ≤ 1272727/15625, so S is smaller by at least 3/171,875. Both round down to 81. S itself is not certified here; a recorded numerical run puts it near 80.34, and Kim and Toàn (2013) list 80 for it after rounding down. With tables they reach 71, and A(18, 8) = 64 (Östergård, 2019).
* *A closed formula for R at distance 8.* It holds for all large even lengths outside one exceptional family (paper). The checks cover 27 lengths with 38,429 shifts and, in the search, all 901 even lengths from 200 to 2000: 900 match, with 991,464 shifts, and n = 536 fails as predicted. The exceptions are lengths where 3n - 8 is the square of a multiple of 4 and n = 16 mod 20; the three smallest are 136, 536, 2136, and there R is at most 225446/225647, 169715328/169724851 and 129676173864/129676629473 of the formula. At 8 lengths of the search R equals the sphere-packing bound exactly.
* *Three incidence rows at once:* five certificates for d = 10 to 16; the strongest row wins, and at d = 16 the last level of stage 2 remains optimal.

**5. Both together** (`stages/05_shell_intersection_sdp`). R is exact. For S and for the combination a rational feasible point and a rational dual solution enclose the optimum; every positive semidefinite matrix is checked by exact elimination:

|  | (25, 8) | (26, 8) |
|---|--:|--:|
| R | 38912/7 = 5558.857… | 1015808/105 = 9674.361… |
| S | 5477.561762 to 5477.568181 | 9697.894401 to 9697.940307 |
| R and S together | 5473.601541 to 5473.625829 | 9649.977880 to 9649.995447 |
| below the smaller of the two by | 3.935933 to 3.966640 | 24.366458 to 24.384024 |

The two formulas for the 117,048 block coefficients of S agree at every position for n = 12 to 28. At (12, 8) and (16, 8) all three optima are equal, 4 and 32. The two programs were also run on real codes, among them the extended Golay code. `screen.txt` is the recorded output of a floating-point search over n = 12 to 28 and d = 6 to 12, which found the two lengths; it proves nothing. `search.py` made it and needs NumPy, SciPy and Clarabel; no check uses either file.

`reference/delsarte_lp.json` has the exact optimum of the even Delsarte program at (25, 8) and (26, 8), for the table at the top, and at (18, 8), each with a distance distribution and dual prices. Rounded down it is 6,474 at (25, 8), the value that Schrijver lists in his Table I.

## What is proved, and how

* **Certificates, by the Python programs of the stages:** everything about the explicit lengths above. No floating-point number enters a decision.
* **Lean 4.37.0, core `Init` only:** 35 elementary lemmas (5, 8, 8, 7 and 7 for stages 1 to 5) about counting, residues, coefficient identities and the rounding step. No `sorry`, no `native_decide`, no added axiom: 32 use `propext`, `Classical.choice` and `Quot.sound`, 2 use `propext` only and 1 uses none. Lean does not check the certificates or the statements that relate codes to the programs.
* **Written proofs, in the paper:** that every code satisfies the programs, the theorems for all large lengths and their densities, the strip of stage 4 and the closed formula of stage 4.

## Recorded runs

Each stage ran with all its checks, Lean on top of `Init` included, on x86_64 (AMD EPYC 7B12) and aarch64 (Arm Cortex-A715 and Cortex-A710), with the same digest, and then `leanchecker --fresh` on x86_64 (AMD EPYC 7B12) and aarch64 (Arm Cortex-X925 and Cortex-A725). The verifiers refused 972 damaged certificates and the runs 15 more damages from outside; each `--fresh` run refused an object file of its package with a damaged header. That makes 992 different damages, each refused on both architectures.

| Stage | source archive (SHA-256) | seconds, x86_64 / aarch64 | digest of the results | --fresh, s |
|--:|---|--:|---|--:|
| 1 | `b3f109a5ba28e365…` | 24 / 21 | `067559c69c0e803f…` | 72 / 32 |
| 2 | `75c7da12823ce439…` | 11 / 10 | `8877b22dc096a5ba…` | 73 / 40 |
| 3 | `51636c2e3559f3ad…` | 21 / 21 | `780a9c719c4faf45…` | 61 / 33 |
| 4 | `d7cf51a0ec50d9d4…` | 35 / 55 | `c8507e5531afb09f…` | 69 / 56 |
| 5 | `2c879304e73182d6…` | 19 / 20 | `1f3290371ac9b623…` | 68 / 709 ¹ |

¹ Paused for 640 s to make room for other work. The files of the stages are unchanged from the source archives; `lean_verification_receipt.json` has all details of the proofs, the axioms of every theorem and the hash of every Lean file. Inside the files the stages keep the working names from their development, in comments and in two Lean namespaces.

## Files

* `verify_all.py`, `verify.py`: fast and complete check. `SHA256SUMS`: hashes of all files. `lean_verification_receipt.json`: the recorded proofs.
* `stages/*/cert.json`: the certificates. `stages/*/verify.py`: their verifiers, with the helpers `inherited.py`, `joint.py`, `boundary.py`, `phase.py`, `eight.py` and `hunt.py` (stage 4) and `model.py` (stage 5). `generate.py` (stage 1) and `verify.py --emit` (stages 2 to 4) write the certificates. `sweep.py`: the search of stage 4.
* `stages/*/lean/`: a Lean package for each stage, with the axioms of every theorem in `Audit.lean`.
* `reference/delsarte_lp.json`: the even Delsarte program at (18, 8), (25, 8) and (26, 8).

## Related work

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Research Reports Supplements 10, 1973: the linear program.
* M. R. Best, A. E. Brouwer, F. J. MacWilliams, A. M. Odlyzko, N. J. A. Sloane, *Bounds for binary codes of length less than 25*, IEEE Trans. Inf. Theory 24 (1978) 81-93, [doi:10.1109/TIT.1978.1055827](https://doi.org/10.1109/TIT.1978.1055827).
* M. R. Best, *Binary codes with a minimum distance of four*, IEEE Trans. Inf. Theory 26 (1980) 738-742, [doi:10.1109/TIT.1980.1056269](https://doi.org/10.1109/TIT.1980.1056269): inequalities for the shells near the complement of a codeword.
* B. Mounits, T. Etzion, S. Litsyn, *Improved upper bounds on sizes of codes*, IEEE Trans. Inf. Theory 48 (2002) 880-886, [doi:10.1109/18.992776](https://doi.org/10.1109/18.992776), and *New upper bounds on codes via association schemes and linear programming*, Adv. Math. Commun. 1 (2007) 173-195, [doi:10.3934/amc.2007.1.173](https://doi.org/10.3934/amc.2007.1.173): linear programs with inequalities for holes, words far from the code.
* A. Schrijver, *New code upper bounds from the Terwilliger algebra and semidefinite programming*, IEEE Trans. Inf. Theory 51 (2005) 2859-2866, [doi:10.1109/TIT.2005.851748](https://doi.org/10.1109/TIT.2005.851748): the program S. Here it is used without the optional bounds for constant-weight codes on single shells; Schrijver notes after his equation (25) that they did not improve his table.
* D. C. Gijswijt, H. D. Mittelmann, A. Schrijver, *Semidefinite code bounds based on quadruple distances*, IEEE Trans. Inf. Theory 58 (2012) 2697-2705, [doi:10.1109/TIT.2012.2184845](https://doi.org/10.1109/TIT.2012.2184845): the best published bounds in the table at the top.
* H. K. Kim, P. T. Toàn, *Improved semidefinite programming bound on sizes of codes*, IEEE Trans. Inf. Theory 59 (2013) 7337-7345, [doi:10.1109/TIT.2013.2277714](https://doi.org/10.1109/TIT.2013.2277714), [arXiv:1212.3467](https://arxiv.org/abs/1212.3467): S with bounds for doubly-constant-weight codes from tables and the inequalities of Mounits, Etzion and Litsyn, solved in floating point; Table I gives 71, 5,465 and 9,649 for (18, 8), (25, 8) and (26, 8).
* P. R. J. Östergård, *The sextuply shortened binary Golay code is optimal*, Des. Codes Cryptogr. 87 (2019) 341-347, [doi:10.1007/s10623-018-0532-z](https://doi.org/10.1007/s10623-018-0532-z): A(18, 8) = 64.
* L. N. Coregliano, F. G. Jeronimo, C. Jones, *A complete linear programming hierarchy for linear codes*, ITCS 2022, LIPIcs 215, 51:1-51:22, [doi:10.4230/LIPIcs.ITCS.2022.51](https://doi.org/10.4230/LIPIcs.ITCS.2022.51), and with N. Linial and E. Loyfer, *Higher-order Delsarte dual LPs: lifting, constructions and completeness*, [arXiv:2501.04854](https://arxiv.org/abs/2501.04854) (2025): hierarchies of linear programs for linear codes. The codes here need not be linear.
* X. Liu, *Integer convolution kernels and strict improvements of the Delsarte linear programming bound for binary codes*, [arXiv:2612.34344](https://arxiv.org/abs/2612.34344) (2026): at distance 6, a linear program on the three shells nearest to the complement of a codeword (Section 8.4) and conditions on complementary pairs (Appendix C). The hierarchy here starts at distance 8.
* P.-C. Tseng, W.-H. Yu, *Integer projections and capacity: new upper bounds for binary codes*, [arXiv:2612.18146](https://arxiv.org/abs/2612.18146) (2026), and Z. Chen, L. Zhu, F. Long, *A cutting-plane method for exact-size code bounds, with fifteen new upper bounds for binary codes* (2026), [doi:10.5281/zenodo.23599648](https://doi.org/10.5281/zenodo.23599648): other recent cuts for binary codes with exact certificates.
* P. Keevash, *The existence of designs*, [arXiv:1401.3665](https://arxiv.org/abs/1401.3665): used in a written proof about long lengths.
* A. E. Brouwer, [*Table of general binary codes*](https://aeb.win.tue.nl/codes/binary-1.html), read on 2026-12-28.

## License

Apache-2.0, for all files of this folder. See `LICENSE`.
