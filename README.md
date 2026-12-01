# Exact O(8) classification of the S^7 2I/2T twist family, exact Riesz crossings, and all-t>0 energy dominance on HP^1

This repository contains a self-contained, exactly verified study of the 240-point
configurations on S^7 obtained by twisting the ten `E_8/2T` lines of H^2 by left cosets of
the binary tetrahedral group `2T` in the icosian group `2I`, together with two exact
results on the associated energy landscape and on the analogous comparison in the
quaternionic projective line HP^1 = S^4.

Everything is exact: the arithmetic is `Z[phi]` (`phi^2 = phi + 1`), `Q(phi)`,
`Q(sqrt2, sqrt3)` and integers. No floating-point decision is taken anywhere.

## Main results

| # | statement | certificate |
|---|---|---|
| 1 | The untwisted configuration is the 240-root tight 7-design of S^7; the other 164 members of the 165-twist family are exact 5-designs. | design moments in `Z[phi]` (Lean + Python) |
| 2 | The 164 five-designs fall into **50** isospectral classes and exactly **120** full-`O(8)` classes, computed from the **true symmetric Gram matrix**; 28 isospectral classes split. | 3-point invariant (Python) |
| 3 | The classification is exact: ten explicit real orthogonal matrices realise exactly the 120 classes. The four non-trivial uniform twists form **one** class (the connecting isometry is a signed permutation of the eight real coordinates, not H-linear), and the forty single-fibre twists form **one** class. | `T^T T = I` (Lean); 240/240 orbit images (Python) |
| 4 | There are exactly **14** certified Riesz `s`-energy crossings between the 50 class representatives, with exact `Q(phi)` sign changes between `s = 2, 4, 6`. | 28 integer sign certificates (Lean) + exact energies (Python) |
| 5 | Erratum: with the generator `b5 = diag(j, -j)` the group `<b1..b5>` closes with exactly 1440 elements; with the printed `diag(j, j)` the closure does not terminate at 1440. | group closure over `Q(sqrt2, sqrt3)` (Python) |
| 6 | For **every** `t > 0` the Laplace energy of `E_8/2T` is strictly smaller than that of the 10-line `2.A_6` system, with the explicit bound `E_{2.A6}(t) - E_{E8}(t) >= 10 (sqrt6 + 2 sqrt3 - 4 sqrt2) t exp(-(2 - sqrt2) t)`. | exact sign decisions in `Q(sqrt2, sqrt3, sqrt6)` (Python) + rational square-root certificates (Lean) |

By Bernstein's theorem, statement 6 implies strict dominance of `E_8/2T` for every
completely monotone potential of the squared chordal distance, in particular for every
Riesz potential with `s > 0`.

## Layout

```
README.md                      this file
CITATION.cff                   citation metadata
paper/main.tex                 the paper (arXiv-style, BibTeX bibliography)
paper/refs.bib                 verified peer-reviewed references
lean/S7_HP1_Classification.lean   zero-import, zero-axiom Lean 4 certificate
python/verify_s7_hp1.py        exact verifier (standard library only)
python/README.md               how to run the verifier and the certificate
```

## Reproducing the results

Requirements: Python 3.8 or newer (standard library only) and, for the kernel check,
Lean 4.36.0.

```
python python/verify_s7_hp1.py          # full verification, exit code 0 on success
lean lean/S7_HP1_Classification.lean    # compiles in a few seconds, empty axiom footprint
```

The verifier rebuilds the family from the definitions, recomputes every number quoted in
the paper, checks that the numbers embedded in the Lean certificate agree with them, runs
the Lean compiler (when a `lean` binary is on `PATH`), checks that every `#print axioms`
line reports an empty footprint, and finally scans the whole package for private
identifiers. It prints one `[PASS]`/`[FAIL]` line per check and exits with status 0 only
if all checks pass. The Lean certificate can be regenerated from the verifier with
`python python/verify_s7_hp1.py --emit-lean`.

To build the paper:

```
cd paper
pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## Notes on method

* The full-`O(8)` invariant is the multiset over ordered pairs `(x, y)` of the pair
  `( <x,y>, deck(x,y) )`, where `deck(x,y)` is the joint histogram of
  `( <x,z>, <y,z> )` over all `z`. It is computed on the true symmetric Gram matrix of the
  explicit `Z[phi]^8` point sets and is invariant under every orthogonal transformation,
  not only under fibre-preserving ones.
* A Gram-preserving bijection of a spanning point set extends uniquely to a linear
  isometry, so the search for isometries is a complete search for Gram-preserving
  bijections; each one found is turned into an explicit `8 x 8` matrix over `Q(phi)` and
  verified point by point on all 240 points. This resolves the ambiguities that colour
  refinement alone leaves open.
* The point-by-point verification of the 240 orbit images lives in the verifier: the
  elaboration of the 240-point `Z[phi]^8` literals alone exceeds a minute in Lean, which is
  incompatible with a fast certificate, whereas the kernel check of the matrices themselves
  is immediate.

## Scope

The classification is exact for the 165-member family studied here (five uniform twists,
forty single-fibre twists and 120 twists from a fixed seed), which is a sample of the
`5^10` twist vectors; no claim is made about the whole twist space.
