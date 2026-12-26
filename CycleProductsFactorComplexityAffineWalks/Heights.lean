/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.HeightDefs
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.BigOperators.Field

/-!
# Heights and the Subspace Theorem for `S`-integer vectors

Lemma 3.1, the facts about `ℤ_S` and `U_S^+` used later (including the product formula (3.1)),
and Corollary 3.4 in the form used in Section 9.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

open Finset

/-- Lemma 3.1(a), second part, in divisibility form: writing `x = a / d` (not necessarily in
lowest terms), the reduced numerator and denominator divide `a` and `d`. -/
theorem dvd_of_eq_div {x : ℚ} {a : ℤ} {d : ℕ} (hd : 0 < d) (h : x = a / d) :
    x.num.natAbs ∣ a.natAbs ∧ x.den ∣ d := by
  have hx : x = Rat.divInt a d := by rw [h, Rat.divInt_eq_div]; push_cast; rfl
  constructor
  · have := Rat.num_dvd a (b := (d : ℤ)) (by exact_mod_cast hd.ne')
    rw [← hx] at this
    exact Int.natAbs_dvd_natAbs.2 this
  · have := Rat.den_dvd a d
    rw [← hx] at this
    exact_mod_cast this

/-! ## Lemma 3.1 -/

/-- Section 3.1: heights are positive, which is needed to divide by them and to take their
logarithms. -/
theorem one_le_height (x : ℚ) : 1 ≤ height x := le_max_of_le_right x.den_pos

/-- `H(0) = 1`, the convention of Section 3.1. -/
theorem height_zero : height 0 = 1 := rfl

/-- The height of an integer `z` is `max(|z|, 1)` (Lemma 3.1(a) with denominator `1`). -/
theorem height_intCast (z : ℤ) : height z = max z.natAbs 1 := by simp [height]

/-- The height of a natural number `n` is `max(n, 1)`. -/
theorem height_natCast (n : ℕ) : height n = max n 1 := by simp [height]

/-- Lemma 3.1(a). -/
theorem height_eq_den_mul (x : ℚ) : (height x : ℚ) = x.den * max 1 |x| := by
  have h1 : (x.den : ℚ) * |x| = (x.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)]; ring
  rw [mul_max_of_nonneg _ _ (by positivity), h1, mul_one, height, Nat.cast_max, max_comm]

/-- Lemma 3.1(a), second part. -/
theorem height_le_of_eq_div {x : ℚ} {a : ℤ} {d : ℕ} (hd : 0 < d) (h : x = a / d) :
    height x ≤ max a.natAbs d := by
  obtain ⟨h1, h2⟩ := dvd_of_eq_div hd h
  apply max_le_max _ (Nat.le_of_dvd hd h2)
  rcases eq_or_ne a 0 with rfl | ha
  · simp [h]
  · exact Nat.le_of_dvd (Int.natAbs_pos.2 ha) h1

/-- Lemma 3.1(c) for the numerator; used for the bounds in Lemma 3.1(b). -/
theorem natAbs_num_le_height (x : ℚ) : x.num.natAbs ≤ height x := le_max_left _ _

/-- Lemma 3.1(c) for the denominator, needed in Lemma 3.1(b) before `den_le_height` is
stated. -/
theorem den_le_height' (x : ℚ) : x.den ≤ height x := le_max_right _ _

/-- Lemma 3.1(b). -/
theorem height_mul_le (x y : ℚ) : height (x * y) ≤ height x * height y := by
  have h : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    push_cast; rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  refine (height_le_of_eq_div (Nat.mul_pos x.den_pos y.den_pos) h).trans (max_le ?_ ?_)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  · exact Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)

/-- Lemma 3.1(b). -/
theorem height_add_le (x y : ℚ) : height (x + y) ≤ 2 * height x * height y := by
  have h : x + y = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    push_cast
    rw [eq_div_iff (mul_ne_zero hx hy)]
    nth_rw 1 [← Rat.num_div_den x, ← Rat.num_div_den y]
    field_simp
  refine (height_le_of_eq_div (Nat.mul_pos x.den_pos y.den_pos) h).trans (max_le ?_ ?_)
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul (natAbs_num_le_height x) (den_le_height' y)
    have h2 := Nat.mul_le_mul (natAbs_num_le_height y) (den_le_height' x)
    nlinarith
  · have h1 := Nat.mul_le_mul (den_le_height' x) (den_le_height' y)
    have := one_le_height x
    nlinarith

/-- Lemma 3.1(b): the height does not see the sign. -/
theorem height_neg (x : ℚ) : height (-x) = height x := by
  simp [height]

/-- Lemma 3.1(b) for differences, used for `x_t - Q(Z)` in Lemma 6.3(b). -/
theorem height_sub_le (x y : ℚ) : height (x - y) ≤ 2 * height x * height y := by
  rw [sub_eq_add_neg, ← height_neg y]; exact height_add_le x (-y)

/-- Lemma 3.1(b), one inequality for the inverse; applied to `x` and `x⁻¹` it gives
`height_inv`. -/
theorem height_inv_le (x : ℚ) : height x⁻¹ ≤ height x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : x⁻¹ = ((x.num.sign * x.den : ℤ) : ℚ) / ((x.num.natAbs : ℕ) : ℚ) := by
    have hn : x.num ≠ 0 := Rat.num_ne_zero.2 hx
    nth_rw 1 [← Rat.num_div_den x]
    rw [inv_div, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, ← Int.cast_abs]
    rcases lt_or_gt_of_ne hn with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; push_cast
      rw [neg_one_mul, neg_div_neg_eq]
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]; push_cast; rw [one_mul]
  refine (height_le_of_eq_div (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) h).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 hx), one_mul,
    Int.natAbs_natCast, height, max_comm]

/-- Lemma 3.1(b). -/
theorem height_inv (x : ℚ) : height x⁻¹ = height x :=
  le_antisymm (height_inv_le x) (by simpa using height_inv_le x⁻¹)

/-- Lemma 3.1(b) for quotients, used for anchors `Q(Z) = g(Z) / (1 - M(Z))`. -/
theorem height_div_le (x y : ℚ) : height (x / y) ≤ height x * height y := by
  rw [div_eq_mul_inv, ← height_inv y]; exact height_mul_le _ _

/-- `H(1) = 1`, the base case of the product bounds in Lemma 3.1(b). -/
theorem height_one : height 1 = 1 := rfl

/-- Lemma 3.1(b) iterated: heights of powers, used for monomials in Section 9. -/
theorem height_pow_le (x : ℚ) (n : ℕ) : height (x ^ n) ≤ height x ^ n := by
  induction n with
  | zero => simp [height_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (height_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- Lemma 3.1(b) iterated with `H(1/x) = H(x)`: heights of integer powers, used for monomials
`∏ M_j^{g_j}` in Lemma 9.2(d). -/
theorem height_zpow_le (x : ℚ) (n : ℤ) : height (x ^ n) ≤ height x ^ n.natAbs := by
  rcases n with n | n
  · simpa using height_pow_le x n
  · rw [zpow_negSucc, height_inv]; exact height_pow_le x _

/-- Lemma 3.1(b) iterated over a finite product. -/
theorem height_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- Lemma 3.1(b) iterated over a finite sum, as in Lemma 9.4(e). -/
theorem height_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    height (∑ i ∈ s, f i) ≤ 2 ^ s.card * ∏ i ∈ s, height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, card_insert_of_notMem ha]
    refine (height_add_le _ _).trans ?_
    calc 2 * height (f a) * height (∑ i ∈ s, f i)
        ≤ 2 * height (f a) * (2 ^ s.card * ∏ i ∈ s, height (f i)) :=
          Nat.mul_le_mul_left _ ih
      _ = 2 ^ (s.card + 1) * (height (f a) * ∏ i ∈ s, height (f i)) := by ring

/-- Lemma 3.1(c). -/
theorem abs_le_height (x : ℚ) : |x| ≤ height x := by
  rw [height_eq_den_mul]
  have : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  nlinarith [le_max_right 1 |x|, le_max_left 1 |x|, abs_nonneg x]

/-- Lemma 3.1(c). -/
theorem den_le_height (x : ℚ) : x.den ≤ height x := le_max_right _ _

/-- Lemma 3.1(c). -/
theorem inv_height_le_abs {x : ℚ} (hx : x ≠ 0) : (height x : ℚ)⁻¹ ≤ |x| := by
  have hH : (0:ℚ) < height x := by exact_mod_cast one_le_height x
  rw [inv_le_iff_one_le_mul₀ hH, height_eq_den_mul]
  have h1 : (x.den : ℚ) * |x| = (x.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos (show (0:ℚ) < x.den by exact_mod_cast x.den_pos)]; ring
  have h2 : (1:ℚ) ≤ x.num.natAbs := by
    exact_mod_cast Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)
  nlinarith [le_max_left 1 |x|, abs_nonneg x]

/-- Lemma 3.1(c), the split of `v_p(x)`: since numerator and denominator are coprime, either
`v_p(x) = v_p(num x) ≥ 0` with `p ∤ den x`, or `v_p(x) = -v_p(den x)`. -/
theorem padicValRat_cases {p : ℕ} (hp : p.Prime) (x : ℚ) :
    (padicValRat p x = padicValNat p x.num.natAbs ∧ padicValNat p x.den = 0) ∨
      padicValRat p x = -(padicValNat p x.den : ℤ) := by
  rw [padicValRat_def, padicValInt]
  by_cases hd : p ∣ x.den
  · right
    have : ¬ p ∣ x.num.natAbs := fun hn => by
      have := Nat.dvd_gcd hn hd
      rw [x.reduced.gcd_eq_one] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    rw [padicValNat.eq_zero_of_not_dvd this]; simp
  · left
    rw [padicValNat.eq_zero_of_not_dvd hd]; simp

/-- Lemma 3.1(d), the bound `-v_p(x) ≤ v_p(den x)`. -/
theorem neg_padicValRat_le {p : ℕ} (hp : p.Prime) (x : ℚ) :
    -padicValRat p x ≤ padicValNat p x.den := by
  rcases padicValRat_cases hp x with ⟨h, h'⟩ | h <;> rw [h] <;> omega

/-- Lemma 3.1(c): `p ^ |v_p(x)| ≤ H(x)` for every prime `p`. -/
theorem pow_natAbs_padicValRat_le_height {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0) :
    p ^ (padicValRat p x).natAbs ≤ height x := by
  rcases padicValRat_cases hp x with ⟨h, -⟩ | h <;> rw [h]
  · rw [Int.natAbs_natCast]
    exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) pow_padicValNat_dvd).trans
      (natAbs_num_le_height x)
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact (Nat.le_of_dvd x.den_pos pow_padicValNat_dvd).trans (den_le_height x)

/-- Lemma 3.1(c),(d): from `2^k ≤ p^k ≤ N ≤ 2^r` read off `k ≤ r`. -/
theorem le_of_pow_le_two_rpow {p k N : ℕ} (hp : p.Prime) (hk : p ^ k ≤ N) {r : ℝ}
    (h : (N : ℝ) ≤ (2 : ℝ) ^ r) : (k : ℝ) ≤ r := by
  have h2 : (2:ℝ) ^ (k : ℝ) ≤ (2:ℝ) ^ r := by
    rw [Real.rpow_natCast]
    calc (2:ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k
      _ ≤ N := by exact_mod_cast hk
      _ ≤ _ := h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).1 h2

/-- Lemma 3.1(c) in the form used with real exponents: `H(x) ≤ 2^r` gives `|v_p(x)| ≤ r`. -/
theorem abs_padicValRat_le_of_height_le {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ≠ 0) {r : ℝ}
    (h : (height x : ℝ) ≤ (2 : ℝ) ^ r) : |((padicValRat p x : ℤ) : ℝ)| ≤ r := by
  have := le_of_pow_le_two_rpow hp (pow_natAbs_padicValRat_le_height hp hx) h
  rwa [Nat.cast_natAbs, Int.cast_abs] at this

/-- Lemma 3.1(d): `den(x) ≤ 2^r` gives `v_p(x) ≥ -r`. -/
theorem neg_le_padicValRat_of_den_le {p : ℕ} (hp : p.Prime) {x : ℚ} (_hx : x ≠ 0) {r : ℝ}
    (h : (x.den : ℝ) ≤ (2 : ℝ) ^ r) : -r ≤ ((padicValRat p x : ℤ) : ℝ) := by
  have h1 := le_of_pow_le_two_rpow hp (Nat.le_of_dvd x.den_pos pow_padicValNat_dvd) h
  have h2 : ((-padicValRat p x : ℤ) : ℝ) ≤ ((padicValNat p x.den : ℤ) : ℝ) :=
    Int.cast_le.2 (neg_padicValRat_le hp x)
  rw [Int.cast_neg, Int.cast_natCast] at h2
  linarith

/-- Lemma 3.1(d), second part. -/
theorem den_sub_le (x y : ℚ) : (x - y).den ≤ x.den * y.den :=
  Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)

/-- Lemma 3.1(e), one factor: `|x|_p ≤ p^{v_p(den x)}`. -/
theorem padicNorm_le_pow_padicValNat_den {p : ℕ} (hp : p.Prime) (x : ℚ) :
    padicNorm p x ≤ (p : ℚ) ^ padicValNat p x.den := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [padicNorm.eq_zpow_of_nonzero hx, ← zpow_natCast]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) (neg_padicValRat_le hp x)

/-- Each factor in Lemma 3.1(e) is at most `max(1, |x|_v)`; at a prime, `|x|_p ≤ den(x)`. -/
theorem padicNorm_le_den {p : ℕ} (hp : p.Prime) (x : ℚ) : padicNorm p x ≤ x.den :=
  (padicNorm_le_pow_padicValNat_den hp x).trans
    (by exact_mod_cast Nat.le_of_dvd x.den_pos pow_padicValNat_dvd)

/-- Lemma 3.1(e) and (3.1): the `S`-part `∏_{p ∈ S} p^{v_p(n)}` of `n ≠ 0` divides `n`. -/
theorem prod_pow_padicValNat_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  classical
  have e1 : ∏ p ∈ S, p ^ padicValNat p n = ∏ p ∈ S, p ^ n.factorization p :=
    prod_congr rfl fun p hp => by rw [Nat.factorization_def n (hS p hp)]
  have e2 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p :=
    (prod_subset inter_subset_left fun p hp hp' => by
      have : p ∉ n.primeFactors := fun h => hp' (mem_inter.2 ⟨hp, h⟩)
      rw [Finsupp.notMem_support_iff.1 (by simpa using this), pow_zero]).symm
  rw [e1, e2]
  exact (prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
    (fun p => p ^ n.factorization p) inter_subset_right).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm)

/-- Lemma 3.1(e): for `x ≠ 0` and a finite set `S` of primes,
`|x| · ∏_{p ∈ S} |x|_p ≤ H(x)`. -/
theorem abs_mul_prod_padicNorm_le_height {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℚ}
    (_hx : x ≠ 0) : |x| * ∏ p ∈ S, padicNorm p x ≤ height x := by
  have h1 : ∏ p ∈ S, padicNorm p x ≤ x.den := by
    calc ∏ p ∈ S, padicNorm p x ≤ ∏ p ∈ S, (p : ℚ) ^ padicValNat p x.den :=
          prod_le_prod₀ (fun p _ => padicNorm.nonneg _)
            (fun p hp => padicNorm_le_pow_padicValNat_den (hS p hp) x)
      _ = ((∏ p ∈ S, p ^ padicValNat p x.den : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ x.den := by
        exact_mod_cast Nat.le_of_dvd x.den_pos (prod_pow_padicValNat_dvd hS x.den_ne_zero)
  rw [height_eq_den_mul]
  calc |x| * ∏ p ∈ S, padicNorm p x ≤ max 1 |x| * x.den :=
        mul_le_mul (le_max_right _ _) h1 (prod_nonneg fun p _ => padicNorm.nonneg _)
          (by positivity)
    _ = _ := mul_comm _ _

/-! ## `ℤ_S` and `U_S^+` -/

section SUnits

variable {S : Finset ℕ}

/-- Integers lie in `ℤ_S`. -/
theorem isSInt_intCast (z : ℤ) : IsSInt S z := fun p hp hd => by
  rw [Rat.den_intCast, Nat.dvd_one] at hd; exact absurd hd hp.one_lt.ne'

/-- Natural numbers lie in `ℤ_S`. -/
theorem isSInt_natCast (n : ℕ) : IsSInt S n := by
  simpa using isSInt_intCast (S := S) (n : ℤ)

/-- The step behind the closure of `ℤ_S` under `+` and `·`: a prime dividing a divisor of
`den x · den y` divides `den x` or `den y`. -/
theorem IsSInt.of_den_dvd {x y z : ℚ} (hx : IsSInt S x) (hy : IsSInt S y)
    (h : z.den ∣ x.den * y.den) : IsSInt S z := fun p hp hd =>
  ((Nat.Prime.dvd_mul hp).1 (hd.trans h)).elim (hx p hp) (hy p hp)

/-- `ℤ_S` is closed under addition. -/
theorem IsSInt.add {x y : ℚ} (hx : IsSInt S x) (hy : IsSInt S y) : IsSInt S (x + y) :=
  hx.of_den_dvd hy (Rat.add_den_dvd x y)

/-- `ℤ_S` is closed under negation. -/
theorem IsSInt.neg {x : ℚ} (hx : IsSInt S x) : IsSInt S (-x) := by
  intro p hp hd; rw [Rat.den_neg_eq_den] at hd; exact hx p hp hd

/-- `ℤ_S` is closed under subtraction. -/
theorem IsSInt.sub {x y : ℚ} (hx : IsSInt S x) (hy : IsSInt S y) : IsSInt S (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- `ℤ_S` is closed under multiplication. -/
theorem IsSInt.mul {x y : ℚ} (hx : IsSInt S x) (hy : IsSInt S y) : IsSInt S (x * y) :=
  hx.of_den_dvd hy (Rat.mul_den_dvd x y)

/-- `ℤ_S` is closed under finite sums, one of the ring properties of `ℤ_S` (Section 3.1). -/
theorem IsSInt.sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, IsSInt S (f i)) :
    IsSInt S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSInt_natCast (S := S) 0
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- `ℤ_S` is closed under finite products. -/
theorem IsSInt.prod {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, IsSInt S (f i)) :
    IsSInt S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSInt_natCast (S := S) 1
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- An `S`-integer has nonnegative valuation at every prime outside `S`. -/
theorem IsSInt.padicValRat_nonneg {x : ℚ} (hx : IsSInt S x) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ S) : 0 ≤ padicValRat p x := by
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd fun hd => hpS (hx p hp hd)]
  simp

/-- `x ∈ ℤ_S` iff `d x ∈ ℤ` for some `d ≥ 1` whose prime factors lie in `S`. -/
theorem isSInt_iff_exists_mul {x : ℚ} :
    IsSInt S x ↔ ∃ d : ℕ, 0 < d ∧ (∀ p : ℕ, p.Prime → p ∣ d → p ∈ S) ∧ ∃ z : ℤ, (d : ℚ) * x = z :=
  by
  constructor
  · intro hx
    exact ⟨x.den, x.den_pos, hx, x.num, Rat.den_mul_eq_num x⟩
  · rintro ⟨d, hd, hdS, z, hz⟩ p hp hpd
    have hx : x = z / d := by
      rw [← hz]; field_simp
    exact hdS p hp (hpd.trans (dvd_of_eq_div hd hx).2)

/-- `1 ∈ U_S^+`. -/
theorem isSUnit_one : IsSUnit S 1 := by
  refine ⟨one_pos, fun p hp h => ?_⟩
  simp only [Rat.num_one, Int.natAbs_one, Rat.den_one, or_self, Nat.dvd_one] at h
  exact absurd h hp.one_lt.ne'

/-- Positive `S`-units are positive. -/
theorem IsSUnit.pos {u : ℚ} (hu : IsSUnit S u) : 0 < u := hu.1

/-- Positive `S`-units are nonzero. -/
theorem IsSUnit.ne_zero {u : ℚ} (hu : IsSUnit S u) : u ≠ 0 := hu.1.ne'

/-- The step behind the closure of `U_S^+` under products and inverses: if `x = a / d` with
`a` and `d` built from primes of `S`, then so is `x`. -/
theorem isSUnit_of_eq_div {x : ℚ} (hx : 0 < x) {a : ℤ} {d : ℕ} (hd : 0 < d) (h : x = a / d)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a.natAbs → p ∈ S) (hdS : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ S) :
    IsSUnit S x := by
  obtain ⟨h1, h2⟩ := dvd_of_eq_div hd h
  exact ⟨hx, fun p hp hpd => hpd.elim (fun h' => ha p hp (h'.trans h1))
    fun h' => hdS p hp (h'.trans h2)⟩

/-- `U_S^+` is closed under multiplication. -/
theorem IsSUnit.mul {u v : ℚ} (hu : IsSUnit S u) (hv : IsSUnit S v) : IsSUnit S (u * v) := by
  refine isSUnit_of_eq_div (mul_pos hu.1 hv.1) (a := u.num * v.num) (d := u.den * v.den)
    (Nat.mul_pos u.den_pos v.den_pos) ?_ ?_ ?_
  · push_cast; rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  · intro p hp hd
    rw [Int.natAbs_mul] at hd
    exact ((Nat.Prime.dvd_mul hp).1 hd).elim (fun h => hu.2 p hp (Or.inl h))
      fun h => hv.2 p hp (Or.inl h)
  · intro p hp hd
    exact ((Nat.Prime.dvd_mul hp).1 hd).elim (fun h => hu.2 p hp (Or.inr h))
      fun h => hv.2 p hp (Or.inr h)

/-- `U_S^+` is closed under inverses. -/
theorem IsSUnit.inv {u : ℚ} (hu : IsSUnit S u) : IsSUnit S u⁻¹ := by
  have hn : 0 < u.num := Rat.num_pos.2 hu.1
  refine isSUnit_of_eq_div (inv_pos.2 hu.1) (a := u.den) (d := u.num.natAbs)
    (Int.natAbs_pos.2 hn.ne') ?_ ?_ ?_
  · nth_rw 1 [← Rat.num_div_den u]
    rw [inv_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]; rfl
  · intro p hp hd; rw [Int.natAbs_natCast] at hd; exact hu.2 p hp (Or.inr hd)
  · intro p hp hd; exact hu.2 p hp (Or.inl hd)

/-- `U_S^+` is closed under division, used for the ratios in Lemma 9.3. -/
theorem IsSUnit.div {u v : ℚ} (hu : IsSUnit S u) (hv : IsSUnit S v) : IsSUnit S (u / v) := by
  rw [div_eq_mul_inv]; exact hu.mul hv.inv

/-- `U_S^+` is closed under natural powers. -/
theorem IsSUnit.pow {u : ℚ} (hu : IsSUnit S u) (n : ℕ) : IsSUnit S (u ^ n) := by
  induction n with
  | zero => simpa using isSUnit_one
  | succ n ih => rw [pow_succ]; exact ih.mul hu

/-- `U_S^+` is closed under integer powers, so monomials take values in `U_S^+` (Section 9.2). -/
theorem IsSUnit.zpow {u : ℚ} (hu : IsSUnit S u) (n : ℤ) : IsSUnit S (u ^ n) := by
  rcases n with n | n
  · simpa using hu.pow n
  · rw [zpow_negSucc]; exact (hu.pow _).inv

/-- `U_S^+` is closed under finite products, used for the common denominator in Corollary 3.4 and
for the monomials of Section 9. -/
theorem IsSUnit.prod {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ i ∈ s, IsSUnit S (f i)) :
    IsSUnit S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSUnit_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- Integer powers of a prime of `S` lie in `U_S^+`. -/
theorem isSUnit_prime_pow {p : ℕ} (hp : p ∈ S) (hpp : p.Prime) (n : ℤ) :
    IsSUnit S ((p : ℚ) ^ n) := by
  refine IsSUnit.zpow ⟨by exact_mod_cast hpp.pos, fun q hq hd => ?_⟩ n
  rw [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] at hd
  rcases hd with hd | hd
  · rwa [(Nat.prime_dvd_prime_iff_eq hq hpp).1 hd]
  · exact absurd (Nat.dvd_one.1 hd) hq.one_lt.ne'

/-- `U_S^+ ⊆ ℤ_S`. -/
theorem IsSUnit.isSInt {u : ℚ} (hu : IsSUnit S u) : IsSInt S u :=
  fun p hp hd => hu.2 p hp (Or.inr hd)

/-- A positive `S`-unit has valuation `0` at every prime outside `S`. -/
theorem IsSUnit.padicValRat_eq_zero {u : ℚ} (hu : IsSUnit S u) {p : ℕ} (hp : p.Prime)
    (hpS : p ∉ S) : padicValRat p u = 0 := by
  rw [padicValRat_def, padicValInt,
    padicValNat.eq_zero_of_not_dvd fun hd => hpS (hu.2 p hp (Or.inr hd)),
    padicValNat.eq_zero_of_not_dvd fun hd => hpS (hu.2 p hp (Or.inl hd))]
  simp

/-- (3.1) for a positive integer: if all prime factors of `n ≠ 0` lie in `S`, then
`n = ∏_{p ∈ S} p^{v_p(n)}`. -/
theorem eq_prod_pow_padicValNat (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hnS : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) : n = ∏ p ∈ S, p ^ padicValNat p n := by
  classical
  have e1 : ∏ p ∈ S, p ^ padicValNat p n = ∏ p ∈ S, p ^ n.factorization p :=
    prod_congr rfl fun p hp => by rw [Nat.factorization_def n (hS p hp)]
  rw [e1]
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := prod_subset (fun p hp =>
        hnS p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      fun p _ hp' => by rw [Finsupp.notMem_support_iff.1 (by simpa using hp'), pow_zero]

/-- (3.1): `u = ∏_{p ∈ S} p^{v_p(u)}`. -/
theorem IsSUnit.eq_prod (hS : ∀ p ∈ S, p.Prime) {u : ℚ} (hu : IsSUnit S u) :
    u = ∏ p ∈ S, (p : ℚ) ^ padicValRat p u := by
  have hn : 0 < u.num := Rat.num_pos.2 hu.1
  have hN := eq_prod_pow_padicValNat hS (Int.natAbs_pos.2 hn.ne').ne'
    fun p hp hd => hu.2 p hp (Or.inl hd)
  have hD := eq_prod_pow_padicValNat hS u.den_ne_zero fun p hp hd => hu.2 p hp (Or.inr hd)
  have e : (u.num : ℚ) = (u.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)]
  have hp0 : ∀ p ∈ S, (p : ℚ) ≠ 0 := fun p hp => by exact_mod_cast (hS p hp).ne_zero
  have hN' : ((u.num.natAbs : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) ^ padicValNat p u.num.natAbs := by
    conv_lhs => rw [hN]
    push_cast; rfl
  have hD' : ((u.den : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) ^ padicValNat p u.den := by
    conv_lhs => rw [hD]
    push_cast; rfl
  calc u = (u.num : ℚ) / u.den := (Rat.num_div_den u).symm
    _ = (∏ p ∈ S, (p : ℚ) ^ padicValNat p u.num.natAbs) /
        ∏ p ∈ S, (p : ℚ) ^ padicValNat p u.den := by
      rw [e, hN', hD']
    _ = ∏ p ∈ S, (p : ℚ) ^ padicValRat p u := by
      rw [← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      rw [padicValRat_def, padicValInt, zpow_sub₀ (hp0 p hp), zpow_natCast, zpow_natCast]

/-- (3.1), the product formula: `|u| · ∏_{p ∈ S} |u|_p = 1`. -/
theorem IsSUnit.abs_mul_prod_padicNorm (hS : ∀ p ∈ S, p.Prime) {u : ℚ} (hu : IsSUnit S u) :
    |u| * ∏ p ∈ S, padicNorm p u = 1 := by
  have e : ∏ p ∈ S, padicNorm p u = u⁻¹ := by
    rw [prod_congr rfl fun p _ => padicNorm.eq_zpow_of_nonzero hu.ne_zero]
    conv_rhs => rw [hu.eq_prod hS]
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun p _ => zpow_neg _ _
  rw [e, abs_of_pos hu.1, mul_inv_cancel₀ hu.ne_zero]

/-- `log₂ u = ∑_{p ∈ S} v_p(u) log₂ p`, from (3.1). -/
theorem IsSUnit.logb_eq_sum (hS : ∀ p ∈ S, p.Prime) {u : ℚ} (hu : IsSUnit S u) :
    Real.logb 2 (u : ℝ) = ∑ p ∈ S, ((padicValRat p u : ℤ) : ℝ) * Real.logb 2 p := by
  have hp0 : ∀ p ∈ S, (p : ℝ) ^ padicValRat p u ≠ 0 := fun p hp =>
    zpow_ne_zero _ (by exact_mod_cast (hS p hp).ne_zero)
  conv_lhs => rw [hu.eq_prod hS]
  push_cast
  rw [Real.logb, Real.log_prod hp0, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [Real.log_zpow, Real.logb, mul_div_assoc]

/-- Two positive `S`-units with the same valuations at all `p ∈ S` are equal. -/
theorem IsSUnit.eq_of_padicValRat_eq (hS : ∀ p ∈ S, p.Prime) {u v : ℚ} (hu : IsSUnit S u)
    (hv : IsSUnit S v) (h : ∀ p ∈ S, padicValRat p u = padicValRat p v) : u = v := by
  rw [hu.eq_prod hS, hv.eq_prod hS]
  exact prod_congr rfl fun p hp => by rw [h p hp]

/-- A positive integer whose prime factors lie in `S` is a positive `S`-unit (used for the
common denominator in Corollary 3.4). -/
theorem isSUnit_natCast {n : ℕ} (hn : 0 < n) (hnS : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    IsSUnit S (n : ℚ) :=
  isSUnit_of_eq_div (by exact_mod_cast hn) (a := n) (d := 1) one_pos (by simp)
    (fun p hp hd => hnS p hp (by simpa using hd))
    (fun p hp hd => absurd (Nat.dvd_one.1 hd) hp.one_lt.ne')

end SUnits

/-! ## Corollary 3.4 -/

/-- Corollary 3.4, the clearing of denominators: for `z ∈ ℤ_S^m` and `D = ∏_j den(z_j)` there
is `w ∈ ℤ^m` with `w = D z` and `max_i |w_i| ≤ ∏_j H(z_j)` (as `|w_i| = |num z_i| ∏_{j ≠ i}
den z_j`). This replaces the reduction to a coprime vector of the written proof: since `D` is
an `S`-unit, the left side of (3.2) does not change when `z` is replaced by `w`. -/
theorem exists_int_mul_den {m : ℕ} (z : Fin m → ℚ) :
    ∃ w : Fin m → ℤ, (∀ i, (w i : ℚ) = ((∏ j, (z j).den : ℕ) : ℚ) * z i) ∧
      ∀ i, (w i).natAbs ≤ ∏ j, height (z j) := by
  refine ⟨fun i => (z i).num * ((∏ j ∈ univ.erase i, (z j).den : ℕ) : ℤ), fun i => ?_,
    fun i => ?_⟩
  · push_cast
    rw [← mul_prod_erase univ (fun j => ((z j).den : ℚ)) (mem_univ i), mul_comm ((z i).den : ℚ),
      mul_assoc, Rat.den_mul_eq_num, mul_comm]
  · rw [Int.natAbs_mul, Int.natAbs_natCast,
      ← mul_prod_erase univ (fun j => height (z j)) (mem_univ i)]
    exact Nat.mul_le_mul (natAbs_num_le_height _) (prod_le_prod fun j _ => den_le_height' _)

/-- Corollary 3.4, with the projective height replaced by the larger quantity `∏_j H(z_j)`
(Lemma 3.2): for linearly independent forms with rational coefficients at `∞` and at each
`p ∈ S`, and `ε > 0`, the nonzero vectors `z ∈ ℤ_S^m` with
`∏_i |L_{i,∞}(z)| · ∏_{p ∈ S} ∏_i |L_{i,p}(z)|_p ≤ (∏_j H(z_j))^{-ε}` lie in finitely many
proper subspaces of `ℚ^m`. -/
theorem subspace_sint (hST : SchlickeweiSubspace) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {m : ℕ} (hm : 2 ≤ m) (L₀ : Fin m → Fin m → ℚ) (L : ℕ → Fin m → Fin m → ℚ)
    (h₀ : LinearIndependent ℚ L₀) (hL : ∀ p ∈ S, LinearIndependent ℚ (L p)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (Fin m → ℚ)), (∀ U ∈ T, U ≠ ⊤) ∧
      ∀ z : Fin m → ℚ, z ≠ 0 → (∀ j, IsSInt S (z j)) →
        (∏ i, |((∑ j, L₀ i j * z j : ℚ) : ℝ)|) *
            ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * z j) : ℚ) : ℝ) ≤
          (∏ j, (height (z j) : ℝ)) ^ (-ε) →
        ∃ U ∈ T, z ∈ U := by
  obtain ⟨T, hT, key⟩ := hST S hS m hm L₀ L h₀ hL ε hε
  refine ⟨T, hT, fun z hz hzS hineq => ?_⟩
  obtain ⟨w, hw, hwH⟩ := exists_int_mul_den z
  set D : ℕ := ∏ j, (z j).den with hD
  have hDpos : 0 < D := prod_pos fun j _ => (z j).den_pos
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  -- `D` is a positive `S`-unit, so `D · ∏_{p ∈ S} |D|_p = 1`.
  have hDunit : IsSUnit S (D : ℚ) := by
    have e : (D : ℚ) = ∏ j, ((z j).den : ℚ) := by rw [hD, Nat.cast_prod]
    rw [e]
    exact IsSUnit.prod fun j _ => isSUnit_natCast (z j).den_pos (hzS j)
  have hprod : (D : ℝ) * ∏ p ∈ S, ((padicNorm p (D : ℚ) : ℚ) : ℝ) = 1 := by
    have := hDunit.abs_mul_prod_padicNorm hS
    rw [abs_of_pos hDunit.pos] at this
    exact_mod_cast this
  -- The left side of (3.2) is the same for `w = D z` and for `z`.
  have e0 : ∀ i, (∑ j, L₀ i j * (w j : ℚ)) = D * ∑ j, L₀ i j * z j := fun i => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hw]; ring
  have e1 : ∀ p i, (∑ j, L p i j * (w j : ℚ)) = D * ∑ j, L p i j * z j := fun p i => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hw]; ring
  have hLHS : (∏ i, |((∑ j, L₀ i j * (w j : ℚ) : ℚ) : ℝ)|) *
        ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * (w j : ℚ)) : ℚ) : ℝ) =
      (∏ i, |((∑ j, L₀ i j * z j : ℚ) : ℝ)|) *
        ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * z j) : ℚ) : ℝ) := by
    have e2 : ∀ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * (w j : ℚ)) : ℚ) : ℝ) =
        ((padicNorm p (D : ℚ) : ℚ) : ℝ) ^ m *
          ∏ i, ((padicNorm p (∑ j, L p i j * z j) : ℚ) : ℝ) := fun p hp => by
      have := Fact.mk (hS p hp)
      simp only [e1, padicNorm.mul, Rat.cast_mul, prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin]
    rw [prod_congr rfl e2, prod_mul_distrib, prod_pow]
    simp only [e0, Rat.cast_mul, abs_mul, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, Rat.cast_natCast, Nat.abs_cast]
    calc (D : ℝ) ^ m * (∏ i, |((∑ j, L₀ i j * z j : ℚ) : ℝ)|) *
          ((∏ p ∈ S, ((padicNorm p (D : ℚ) : ℚ) : ℝ)) ^ m *
            ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * z j) : ℚ) : ℝ))
        = ((D : ℝ) * ∏ p ∈ S, ((padicNorm p (D : ℚ) : ℚ) : ℝ)) ^ m *
          ((∏ i, |((∑ j, L₀ i j * z j : ℚ) : ℝ)|) *
            ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * z j) : ℚ) : ℝ)) := by
          rw [mul_pow]; ring
      _ = _ := by rw [hprod, one_pow, one_mul]
  -- `w ≠ 0`, and `1 ≤ max_i |w_i| ≤ ∏_j H(z_j)`.
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hz
  have hwj₀ : w j₀ ≠ 0 := fun h => by
    have := hw j₀
    rw [h, Int.cast_zero, eq_comm] at this
    exact hj₀ ((mul_eq_zero.1 this).resolve_left hD0)
  have hw0 : w ≠ 0 := fun h => hwj₀ (by rw [h]; rfl)
  have hsup1 : (1 : ℝ) ≤ ((univ.sup fun j => (w j).natAbs : ℕ) : ℝ) := by
    exact_mod_cast (Int.natAbs_pos.2 hwj₀).trans_le
      (le_sup (f := fun j => (w j).natAbs) (mem_univ j₀))
  have hsupH : ((univ.sup fun j => (w j).natAbs : ℕ) : ℝ) ≤ ∏ j, (height (z j) : ℝ) := by
    exact_mod_cast Finset.sup_le fun i _ => hwH i
  obtain ⟨U, hU, hwU⟩ := key w hw0 (by
    rw [hLHS]
    exact hineq.trans (Real.rpow_le_rpow_of_nonpos (by linarith) hsupH (by linarith)))
  refine ⟨U, hU, ?_⟩
  have hz' : z = (D : ℚ)⁻¹ • fun j => (w j : ℚ) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, hw, inv_mul_cancel_left₀ hD0]
  rw [hz']
  exact U.smul_mem _ hwU

end CycleProductsFactorComplexityAffineWalks
