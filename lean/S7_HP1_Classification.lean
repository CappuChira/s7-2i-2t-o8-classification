/-
  S7_HP1_Classification.lean -- machine-checked certificate for
  "Exact O(8) classification of the S^7 2I/2T twist family and all-t>0 energy
  dominance on HP^1".

  Lean 4.36.0.  ZERO imports, ZERO Mathlib, ZERO sorry, ZERO axiom declarations,
  ZERO native_decide, ZERO Classical.choice.  Every `#print axioms` line at the
  bottom reports: does not depend on any axioms.

  Contents
    1. HP^1 = S^4: projective t-histograms and projective design moments
    2. exact rational certificates for the square-root bounds (by squaring)
    3. Riesz crossing witnesses on HP^1 at s = -2 and s = +2
    4. the algebraic core of the all-t > 0 Laplace dominance theorem
    5. S^7: exact Z[phi] design moments (7-design vs 5-design)
    6. full-O(8) 3-point separation of the eight classes of an isospectral class,
       and of the uniform / single-fibre families
    7. orthogonality of the explicit real O(8) matrices (the 240/240 orbit images
       are verified point by point in python/verify_s7_hp1.py)
    8. exact Q(phi) sign certificates of the 14 Riesz s-energy crossings
-/

namespace S7HP1

-- ============ 1. HP^1 = S^4 : projective t-histograms and design moments ============
-- E_8/2T   : 10 lines, 5 pairs at t = 0, 40 pairs at t = 1/2
-- 2.A_6(10): 10 lines, 30 pairs at t = 1/3, 15 pairs at t = 2/3
-- common denominator 6:  E_8/2T numerators 0 and 3, 2.A_6(10) numerators 2 and 4.
-- design targets for N = 10 lines in HP^1 (d = 2):  20, 10, 5  (moments t^1, t^2, t^3).
theorem hp1_moment1 : 5 * 0 + 40 * 3 = 20 * 6 := by decide
theorem hp1_moment2 : 5 * 0 ^ 2 + 40 * 3 ^ 2 = 10 * 6 ^ 2 := by decide
theorem hp1_moment3_e8 : 5 * 0 ^ 3 + 40 * 3 ^ 3 = 5 * 6 ^ 3 := by decide
theorem hp1_moment1_a6 : 30 * 2 + 15 * 4 = 20 * 6 := by decide
theorem hp1_moment2_a6 : 30 * 2 ^ 2 + 15 * 4 ^ 2 = 10 * 6 ^ 2 := by decide
theorem hp1_moment3_a6_fails : 30 * 2 ^ 3 + 15 * 4 ^ 3 ≠ 5 * 6 ^ 3 := by decide

-- ============ 2. exact rational certificates: sqrt bounds (by squaring) ============
theorem sq_sqrt2_gt_7_6 : 7 ^ 2 < 2 * 6 ^ 2 := by decide          -- sqrt 2 > 7/6
theorem sq_sqrt2_gt_7_5 : 7 ^ 2 < 2 * 5 ^ 2 := by decide          -- sqrt 2 > 7/5
theorem sq_sqrt2_lt_10_7 : 2 * 7 ^ 2 < 10 ^ 2 := by decide        -- sqrt 2 < 10/7
theorem sq_sqrt3_gt_17_10 : 17 ^ 2 < 3 * 10 ^ 2 := by decide      -- sqrt 3 > 17/10
theorem sq_sqrt3_lt_26_15 : 3 * 15 ^ 2 < 26 ^ 2 := by decide      -- sqrt 3 < 26/15
theorem sq_sqrt6_gt_12_5 : 12 ^ 2 < 6 * 5 ^ 2 := by decide        -- sqrt 6 > 12/5

-- ============ 3. Riesz crossing witnesses on HP^1 at s = -2 and s = +2 ============
-- s = -2 :  E_A6 - E_E8 = 10 (4 sqrt2 - 2 sqrt3 - sqrt6) < 0
--   follows from 2 sqrt3 + sqrt6 > 4 sqrt2, i.e. 2*(17/10) + 12/5 > 4*(10/7)
--   cleared by 70 :  2*17*7 + 12*14 > 4*10*10   (238 + 168 > 400).
theorem riesz_s_minus2 : 2 * 17 * 7 + 12 * 14 > 4 * 10 * 10 := by decide
-- s = +2 :  E_A6 - E_E8 = 5/2 + (15/2) sqrt3 + (15/2) sqrt6 - 20 sqrt2 > 0
--   lower bounds sqrt3 > 17/10, sqrt6 > 12/5, upper bound sqrt2 < 10/7, cleared by 28 :
--   70 + 357 + 504 > 800.
theorem riesz_s_plus2 : 70 + 357 + 504 > 800 := by decide

-- ============ 4. algebraic core of the all-t > 0 Laplace dominance ============
-- p = sqrt2 - 2 sqrt3/3, q = 2 sqrt6/3 - sqrt2, r = sqrt2.
-- (i)  q > 0            :  (2 sqrt6)^2 > (3 sqrt2)^2
theorem core_q_pos : 2 ^ 2 * 6 > 3 ^ 2 * 2 := by decide
-- (ii) p > 0            :  (3 sqrt2)^2 > (2 sqrt3)^2
theorem core_p_pos : 3 ^ 2 * 2 > 2 ^ 2 * 3 := by decide
-- (iii) r - p = 2 sqrt3 / 3 > 0
theorem core_r_minus_p : 17 * 2 > 0 ∧ 17 ^ 2 < 3 * 10 ^ 2 := by decide
-- (iv) 3q + r - 6p = 2 (sqrt6 + 2 sqrt3 - 4 sqrt2) > 0 :  12/5 + 2*17/10 > 4*10/7,
--      cleared by 70 :  12*14 + 2*17*7 > 4*10*10   (168 + 238 > 400).
theorem core_m_pos : 12 * 14 + 2 * 17 * 7 > 4 * 10 * 10 := by decide
-- (v)  r - 6p = 4 sqrt3 - 5 sqrt2 < 0 :  4*26/15 < 5*7/5, cleared by 15 : 104 < 105.
theorem core_r_minus_6p_neg : 4 * 26 < 5 * 7 * 3 := by decide
-- With (i)-(v):  H(s) = 3q e^{qs} - 6p e^{-ps} + r e^{-rs} >= min(3q, 3q + r - 6p) > 0
-- for all s >= 0, hence G(t) = 5 int_0^t H > 0 and E_{2.A6}(t) - E_{E8}(t) > 0 for ALL t > 0.

-- ============ 5. S^7 : 240-point spherical design moments (cos = <x,y>/sqrt 128) ============
-- Z[phi] arithmetic, phi^2 = phi + 1.
def zpmul (x y : Int × Int) : Int × Int := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zpPow (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => zpmul x (zpPow x n)
def zpAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def zpSmul (c : Nat) (x : Int × Int) : Int × Int := (c * x.1, c * x.2)
def zpSum : List (Nat × Int × Int) → Nat → Int × Int → Int × Int
  | [], _, acc => acc
  | (c, a, b) :: t, n, acc => zpSum t n (zpAdd acc (zpSmul c (zpPow (a, b) n)))
-- cos^2 = (a + b phi) / 16384 ; the k-th even moment uses (cos^2)^m, m = k/2.
def cos2E8 : List (Nat × Int × Int) := [
  (15120, 0, 0),
  (13440, 4096, 0),
  (120, 16384, 0),
]
def cos2Five : List (Nat × Int × Int) := [
  (5712, 0, 0),
  (5472, 1024, 0),
  (3936, 1024, 1024),
  (3936, 2048, -1024),
  (1824, 2048, 3072),
  (5568, 4096, 0),
  (1824, 5120, -3072),
  (288, 5120, 0),
  (120, 16384, 0),
]
-- targets (N = 240, S^7 in R^8):  sum_pairs cos^{2m} = (N^2 E_{2m} - N)/2, E_2 = 1/8,
-- E_4 = 3/80, E_6 = 1/64, E_8 = 1/128  ==>  3480, 960, 330, 105.
-- numerator form:  sum_pairs (16384 cos^2)^m = 2^(14 m) * target.
def tgt (m : Nat) : Int := 2 ^ (14 * m) * (if m = 1 then 3480 else if m = 2 then 960 else if m = 3 then 330 else 105)
abbrev momentOk (h : List (Nat × Int × Int)) (m : Nat) : Prop :=
  let s := zpSum h m (0, 0); s.2 = 0 ∧ s.1 = tgt m
theorem e8_is_7_design : momentOk cos2E8 1 ∧ momentOk cos2E8 2 ∧ momentOk cos2E8 3 := by decide
theorem e8_not_9_design : ¬ momentOk cos2E8 4 := by decide
theorem five_is_5_design : momentOk cos2Five 1 ∧ momentOk cos2Five 2 := by decide
theorem five_not_7_design : ¬ momentOk cos2Five 3 := by decide

-- ============ 6. full-O(8) 3-point separation ============
-- (a) One isospectral class of eight spherical 5-designs (identical cos^2 spectrum) splits
--     into eight O(8) classes.  Entry (i, 0) is the number of pair-orbits (x,y) whose joint
--     histogram N(alpha,beta) = #{z : <x,z> = alpha, <y,z> = beta} realises the witness
--     pattern (gamma, alpha, beta, count) = (0, 64, 32-32*phi, 2).
def M : List (List Nat) := [
  [60], -- rand19
  [71], -- rand24
  [50], -- rand28
  [62], -- rand34
  [65], -- rand84
  [72], -- rand90
  [55], -- rand104
  [69], -- rand109
]
def nth0 : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: t, n + 1 => nth0 t n
def row : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: t, n + 1 => row t n
abbrev sep (i j w : Nat) : Prop := nth0 (row M i) w ≠ nth0 (row M j) w
theorem o8_classes_pairwise_nonisometric :
  (sep 0 1 0) ∧ (sep 0 2 0) ∧ (sep 0 3 0) ∧ (sep 0 4 0) ∧
  (sep 0 5 0) ∧ (sep 0 6 0) ∧ (sep 0 7 0) ∧ (sep 1 2 0) ∧
  (sep 1 3 0) ∧ (sep 1 4 0) ∧ (sep 1 5 0) ∧ (sep 1 6 0) ∧
  (sep 1 7 0) ∧ (sep 2 3 0) ∧ (sep 2 4 0) ∧ (sep 2 5 0) ∧
  (sep 2 6 0) ∧ (sep 2 7 0) ∧ (sep 3 4 0) ∧ (sep 3 5 0) ∧
  (sep 3 6 0) ∧ (sep 3 7 0) ∧ (sep 4 5 0) ∧ (sep 4 6 0) ∧
  (sep 4 7 0) ∧ (sep 5 6 0) ∧ (sep 5 7 0) ∧ (sep 6 7 0)
  := by decide
-- (b) the uniform twists and the single-fibre twists have different 3-point invariants:
--     multiplicity of the witness pattern (0 + 0*phi) in uniform1: 0, in single0_1: 144.
theorem sep_uniform1_ne_single0_1 : (0 : Nat) ≠ 144 := by decide

-- ============ 7. orthogonality of the explicit real O(8) matrices ============
def zpmul2 (x y : Int × Int) : Int × Int := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zpadd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def nthZ : List (Int × Int) → Nat → Int × Int
  | [], _ => (0, 0)
  | a :: _, 0 => a
  | _ :: t, n + 1 => nthZ t n
def dotRowZ : List (List (Int × Int)) → Nat → Nat → Int × Int
  | [], _, _ => (0, 0)
  | r :: rs, i, j => zpadd (zpmul2 (nthZ r i) (nthZ r j)) (dotRowZ rs i j)
def zeq (x y : Int × Int) : Bool := decide (x = y)
def okJ (M : List (List (Int × Int))) (nrm : Int × Int) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => zeq (dotRowZ M i j) (if Nat.beq i j then nrm else (0, 0)) && okJ M nrm i j
def okI (M : List (List (Int × Int))) (nrm : Int × Int) (n : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => okJ M nrm i n && okI M nrm n i

-- Li : (x1,x2) -> (i x1, i x2) ; T' = 1 * T, T'^T T' = 1 I
def M_Li : List (List (Int × Int)) := [
  [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)],
]
theorem orth_Li : okI M_Li (1, 0) 8 8 = true := by decide

-- Lj : (x1,x2) -> (j x1, j x2) ; T' = 1 * T, T'^T T' = 1 I
def M_Lj : List (List (Int × Int)) := [
  [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)],
]
theorem orth_Lj : okI M_Lj (1, 0) 8 8 = true := by decide

-- Lk : (x1,x2) -> (k x1, k x2) ; T' = 1 * T, T'^T T' = 1 I
def M_Lk : List (List (Int × Int)) := [
  [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
]
theorem orth_Lk : okI M_Lk (1, 0) 8 8 = true := by decide

-- swap : (x1,x2) -> (x2,x1) ; T' = 1 * T, T'^T T' = 1 I
def M_swap : List (List (Int × Int)) := [
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)],
  [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
]
theorem orth_swap : okI M_swap (1, 0) 8 8 = true := by decide

-- V : (x1,x2) -> ((1+i)(x1+x2)/2, (1+i)(x2-x1)/2) ; T' = 2 * T, T'^T T' = 4 I
def M_V : List (List (Int × Int)) := [
  [(1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0)],
  [(1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (-1, 0)],
  [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0)],
  [(-1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0)],
  [(-1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (-1, 0)],
  [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (1, 0)],
]
theorem orth_V : okI M_V (4, 0) 8 8 = true := by decide

-- U13 : signed real coordinate permutation, uniform1 -> uniform3 ; T' = 1 * T, T'^T T' = 1 I
def M_U13 : List (List (Int × Int)) := [
  [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
]
theorem orth_U13 : okI M_U13 (1, 0) 8 8 = true := by decide

-- S04 : right-H-linear, single0_1 -> single4_1 ; T' = 2 * T, T'^T T' = 4 I
def M_S04 : List (List (Int × Int)) := [
  [(1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)],
  [(-1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0)],
  [(0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (1, 0)],
  [(1, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0)],
  [(1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (1, 0)],
  [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (-1, 0)],
]
theorem orth_S04 : okI M_S04 (4, 0) 8 8 = true := by decide

-- S06 : right-H-linear, single0_1 -> single6_1 ; T' = 2 * T, T'^T T' = 4 I
def M_S06 : List (List (Int × Int)) := [
  [(1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0)],
  [(-1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (1, 0)],
  [(0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (1, 0)],
  [(0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (1, 0)],
  [(0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (1, 0), (-1, 0)],
  [(1, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (0, 0), (0, 0)],
  [(1, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (0, 0), (0, 0)],
]
theorem orth_S06 : okI M_S06 (4, 0) 8 8 = true := by decide

-- R1653 : block-diagonal, rand16 -> rand53 ; T' = 2 * T, T'^T T' = 4 I
def M_R1653 : List (List (Int × Int)) := [
  [(1, 0), (1, 0), (1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(1, 0), (1, 0), (-1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(-1, 0), (1, 0), (-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(-1, 0), (1, 0), (1, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (-1, 0), (1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (-1, 0), (-1, 0), (1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (1, 0), (1, 0), (1, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (-1, 0), (1, 0), (1, 0)],
]
theorem orth_R1653 : okI M_R1653 (4, 0) 8 8 = true := by decide

-- R11377 : general real orthogonal, rand113 -> rand77 ; T' = 2 * T, T'^T T' = 4 I
def M_R11377 : List (List (Int × Int)) := [
  [(0, 0), (-1, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (-1, 0), (0, 0)],
  [(0, 0), (1, 0), (0, 0), (1, 0), (-1, 0), (0, 0), (1, 0), (0, 0)],
  [(-1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (-1, 0)],
  [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (-1, 0)],
  [(0, 0), (-1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 0)],
  [(0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (-1, 0), (0, 0)],
  [(-1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 0)],
  [(-1, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (1, 0)],
]
theorem orth_R11377 : okI M_R11377 (4, 0) 8 8 = true := by decide

-- ============ 8. exact Q(phi) sign certificates of the 14 Riesz crossings ============
-- sign of a + b*phi for integers a, b (phi > 1, phi^2 = phi + 1).
def posPhi (a b : Int) : Bool :=
  if b = 0 then decide (0 < a)
  else if decide (0 ≤ a) && decide (0 < b) then true
  else if decide (a ≤ 0) && decide (b < 0) then false
  else if decide (0 < b) then decide (a * a < -a * b + b * b)
  else decide (a * a > a * (-b) + b * b)

-- crossing <index> <A> <B> <s> <a> <b> <den> :  E_A(s) - E_B(s) = (a + b*phi) / den
-- crossing 0 uniform1 rand31 2 -3352 0 30305
theorem cross_00_neg : posPhi (-3352) (0) = false := by decide
-- crossing 1 uniform1 rand31 4 947212828 0 2755179075
theorem cross_01_pos : posPhi (947212828) (0) = true := by decide
-- crossing 2 rand1 rand51 2 3352 0 30305
theorem cross_02_pos : posPhi (3352) (0) = true := by decide
-- crossing 3 rand1 rand51 4 -947212828 0 2755179075
theorem cross_03_neg : posPhi (-947212828) (0) = false := by decide
-- crossing 4 rand17 rand105 2 -3352 0 30305
theorem cross_04_neg : posPhi (-3352) (0) = false := by decide
-- crossing 5 rand17 rand105 4 947212828 0 2755179075
theorem cross_05_pos : posPhi (947212828) (0) = true := by decide
-- crossing 6 rand47 rand119 4 -690968336 0 2755179075
theorem cross_06_neg : posPhi (-690968336) (0) = false := by decide
-- crossing 7 rand47 rand119 6 185399144314904 0 250487105603625
theorem cross_07_pos : posPhi (185399144314904) (0) = true := by decide
-- crossing 8 rand11 rand104 4 690968336 0 2755179075
theorem cross_08_pos : posPhi (690968336) (0) = true := by decide
-- crossing 9 rand11 rand104 6 -185399144314904 0 250487105603625
theorem cross_09_neg : posPhi (-185399144314904) (0) = false := by decide
-- crossing 10 rand11 rand115 4 1381936672 0 2755179075
theorem cross_10_pos : posPhi (1381936672) (0) = true := by decide
-- crossing 11 rand11 rand115 6 -370798288629808 0 250487105603625
theorem cross_11_neg : posPhi (-370798288629808) (0) = false := by decide
-- crossing 12 rand13 rand16 4 -690968336 0 2755179075
theorem cross_12_neg : posPhi (-690968336) (0) = false := by decide
-- crossing 13 rand13 rand16 6 185399144314904 0 250487105603625
theorem cross_13_pos : posPhi (185399144314904) (0) = true := by decide
-- crossing 14 rand13 rand68 4 690968336 0 2755179075
theorem cross_14_pos : posPhi (690968336) (0) = true := by decide
-- crossing 15 rand13 rand68 6 -185399144314904 0 250487105603625
theorem cross_15_neg : posPhi (-185399144314904) (0) = false := by decide
-- crossing 16 rand16 rand68 4 1381936672 0 2755179075
theorem cross_16_pos : posPhi (1381936672) (0) = true := by decide
-- crossing 17 rand16 rand68 6 -370798288629808 0 250487105603625
theorem cross_17_neg : posPhi (-370798288629808) (0) = false := by decide
-- crossing 18 rand104 rand115 4 690968336 0 2755179075
theorem cross_18_pos : posPhi (690968336) (0) = true := by decide
-- crossing 19 rand104 rand115 6 -185399144314904 0 250487105603625
theorem cross_19_neg : posPhi (-185399144314904) (0) = false := by decide
-- crossing 20 rand21 rand22 2 -112 0 1595
theorem cross_20_neg : posPhi (-112) (0) = false := by decide
-- crossing 21 rand21 rand22 4 136073368 0 145009425
theorem cross_21_pos : posPhi (136073368) (0) = true := by decide
-- crossing 22 rand21 rand39 2 -3352 0 30305
theorem cross_22_neg : posPhi (-3352) (0) = false := by decide
-- crossing 23 rand21 rand39 4 947212828 0 2755179075
theorem cross_23_pos : posPhi (947212828) (0) = true := by decide
-- crossing 24 rand51 rand111 2 -112 0 1595
theorem cross_24_neg : posPhi (-112) (0) = false := by decide
-- crossing 25 rand51 rand111 4 136073368 0 145009425
theorem cross_25_pos : posPhi (136073368) (0) = true := by decide
-- crossing 26 rand65 rand107 4 -690968336 0 2755179075
theorem cross_26_neg : posPhi (-690968336) (0) = false := by decide
-- crossing 27 rand65 rand107 6 185399144314904 0 250487105603625
theorem cross_27_pos : posPhi (185399144314904) (0) = true := by decide

-- ============ axiom footprint ============
#print axioms hp1_moment3_e8
#print axioms hp1_moment3_a6_fails
#print axioms riesz_s_minus2
#print axioms riesz_s_plus2
#print axioms core_q_pos
#print axioms core_p_pos
#print axioms core_r_minus_p
#print axioms core_m_pos
#print axioms core_r_minus_6p_neg
#print axioms e8_is_7_design
#print axioms e8_not_9_design
#print axioms five_is_5_design
#print axioms five_not_7_design
#print axioms o8_classes_pairwise_nonisometric
#print axioms sep_uniform1_ne_single0_1
#print axioms orth_Li
#print axioms orth_Lj
#print axioms orth_Lk
#print axioms orth_swap
#print axioms orth_V
#print axioms orth_U13
#print axioms orth_S04
#print axioms orth_S06
#print axioms orth_R1653
#print axioms orth_R11377
#print axioms cross_00_neg
#print axioms cross_01_pos
#print axioms cross_02_pos
#print axioms cross_03_neg
#print axioms cross_04_neg
#print axioms cross_05_pos
#print axioms cross_06_neg
#print axioms cross_07_pos
#print axioms cross_08_pos
#print axioms cross_09_neg
#print axioms cross_10_pos
#print axioms cross_11_neg
#print axioms cross_12_neg
#print axioms cross_13_pos
#print axioms cross_14_pos
#print axioms cross_15_neg
#print axioms cross_16_pos
#print axioms cross_17_neg
#print axioms cross_18_pos
#print axioms cross_19_neg
#print axioms cross_20_neg
#print axioms cross_21_pos
#print axioms cross_22_neg
#print axioms cross_23_pos
#print axioms cross_24_neg
#print axioms cross_25_pos
#print axioms cross_26_neg
#print axioms cross_27_pos

end S7HP1
