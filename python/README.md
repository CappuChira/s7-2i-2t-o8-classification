# Verification guide

## `verify_s7_hp1.py`

Pure standard-library Python (3.8 or newer). No third-party packages, no network, no
floating-point decisions. Run it from anywhere:

```
python python/verify_s7_hp1.py
```

Exit code 0 means that every check passed. The run takes well under a minute on a current
laptop; almost all of it is the exact three-point invariant of the 165 configurations.

What it verifies, in order:

1. **Family.** `2T` has 24 elements, `2I` has 120, `2I/2T` has 5 left cosets, the point
   universe has 1200 distinct points of `Z[phi]^8`, and the family has 165 members.
2. **Gram matrices.** The fast symmetric Gram matrix (extended by the right-`2T`
   invariance) equals the brute-force Gram matrix computed from the point vectors.
3. **Classification.** Design strengths (one 7-design, 164 five-designs), 50 isospectral
   classes, 120 three-point classes, 28 split isospectral classes, the two classes of the
   uniform / single-fibre family, and the separating witness of an eight-member
   isospectral class.
4. **Explicit isometries.** Each of the ten generators satisfies `T^T T = I` in `Q(phi)`;
   for every generator edge the image of the 240-point set is checked point by point
   (240/240, exact); the orbits of the generated group are compared with the three-point
   classes and must coincide (120 classes).
5. **Riesz crossings.** Exact `Q(phi)` energies `E_2, E_4, E_6` of the 50 class
   representatives, the 14 certified crossings, `E_{-2} = 57600`, and the strict
   minimality of the 7-design at `s = 2`.
6. **HP^1.** Exact closure of the groups of orders 24, 120, 720 and 1440, the failure of
   the printed generator, the two 10-line histograms, the projective design strengths, the
   exact sign decisions in `Q(sqrt2, sqrt3, sqrt6)` and the symbolic identity behind the
   all-`t > 0` bound.
7. **Lean certificate.** Source hygiene (no `sorry`, no `axiom`, no `native_decide`, no
   imports), agreement of every matrix, sign certificate and table with the values
   recomputed here, and, when a `lean` binary is on `PATH`, compilation plus the empty
   axiom footprint of every `#print axioms` line.
8. **Hygiene.** A scan of the whole package for private identifiers, with the patterns
   written as split string literals so that the scanner never matches itself.

## Regenerating the certificate

```
python python/verify_s7_hp1.py --emit-lean
```

writes `lean/S7_HP1_Classification.lean` from the data recomputed in that run. The file is
deterministic, so regenerating it reproduces the shipped certificate byte for byte.

## Running the Lean certificate by hand

```
lean lean/S7_HP1_Classification.lean
```

The file has no imports and no Mathlib dependency, so a bare `lean` invocation is enough.
Every `#print axioms` line in the output must read
`'S7HP1.<name>' does not depend on any axioms`.
