/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsMono
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Real rates and monomial sums (Sections 9.2–9.3: Lemmas 9.2(c), 9.4 and 9.5)

The rate of a rational sequence `x` is the limit along `𝓤` of `k_i⁻¹ log₂ |x(i)|`; it exists
whenever `x` is `𝓤`-almost always nonzero and `H(x(i)) ≤ 2^{C k_i}` (`Gd`), since the
normalized logarithm is then bounded. Rates add under products and are monotone under
inequalities `|x| ≤ c 2^{t k} |y|`. The rate of the monomial with exponent `g` is `ρ g`
(Lemma 9.2(c)); it vanishes on `Kc`.

An element of the ring `ℛ` of Lemma 9.4 is represented by a finitely supported family
`P : (ℕ →₀ ℤ) →₀ ℚ` of coefficients, with value `evF P i = ∑_g P g ∏_j (Mt i j)^{g_j}`, where
`Mt i j` is `M_j(i)` for `j ≤ N_i` and `1` otherwise. A representation is *reduced* when its
exponents have pairwise distinct classes; every element has one (`exists_reduced`, Lemma 9.4(a)), a
nonzero reduced one is `𝓤`-almost always nonzero (Lemma 9.4(b), from Lemma 9.3), and its rate is the
largest `ρ` of its exponents (`rate_reduced`, Lemma 9.5(a), from the Subspace Theorem).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset Topology

variable {S : Finset ℕ} (sys : System S)

/-- The normalized logarithm `k_i⁻¹ log₂ |x(i)|` whose limit is the rate (Section 9.3). -/
noncomputable def lr (x : ℕ → ℚ) (i : ℕ) : ℝ := Real.logb 2 |(x i : ℝ)| / (sys.k i : ℝ)

/-- The rate `lim_i k_i⁻¹ log₂ |x(i)|` along `𝓤` (the quantities `α_ι`, `w_j`, `ρ(μ)`, `ρ(f)` of
Sections 9.1–9.3); it is meaningful when the limit exists, see `Gd.tendsto`. -/
noncomputable def rate (x : ℕ → ℚ) : ℝ := limUnder 𝓤 (lr sys x)

/-- Height growth at most exponential in `k_i` (Lemmas 9.2(d) and 9.4(e)). -/
def HB (x : ℕ → ℚ) : Prop := ∃ C : ℝ, ∀ᶠ i in 𝓤, (height (x i) : ℝ) ≤ (2 : ℝ) ^ (C * (sys.k i : ℝ))

/-- A sequence with a rate: `𝓤`-almost always nonzero, with exponentially bounded height. -/
def Gd (x : ℕ → ℚ) : Prop := HB sys x ∧ ∀ᶠ i in 𝓤, x i ≠ 0

variable {sys}

/-- The scale `k_i` is positive. -/
theorem k_pos (i : ℕ) : (0 : ℝ) < sys.k i := by
  have := sys.one_le_k i
  exact_mod_cast this

/-- The scale `k_i` is at least `1`. -/
theorem one_le_k (i : ℕ) : (1 : ℝ) ≤ sys.k i := by exact_mod_cast sys.one_le_k i

/-- `k_i → ∞` along `𝓤`. -/
theorem tendsto_k_U (sys : System S) : Tendsto (fun i => (sys.k i : ℝ)) 𝓤 atTop :=
  (tendsto_natCast_atTop_atTop.comp sys.tendsto_k).mono_left nsU_le_atTop

/-- Lemma 3.1(c) in logarithmic form: `|log₂ |x|| ≤ r` when `x ≠ 0` and `H(x) ≤ 2^r`. -/
theorem abs_logb_le {x : ℚ} (hx : x ≠ 0) {r : ℝ} (h : (height x : ℝ) ≤ (2 : ℝ) ^ r) :
    |Real.logb 2 (|(x : ℝ)|)| ≤ r := by
  have hx' : (0 : ℝ) < |(x : ℝ)| := abs_pos.2 (by exact_mod_cast hx)
  have hH : (0 : ℝ) < height x := by exact_mod_cast (one_le_height x)
  have h1 : |(x : ℝ)| ≤ height x := by exact_mod_cast abs_le_height x
  have h2 : ((height x : ℝ))⁻¹ ≤ |(x : ℝ)| := by
    have h0 := inv_height_le_abs hx
    have : ((((height x : ℚ))⁻¹ : ℚ) : ℝ) ≤ ((|x| : ℚ) : ℝ) := by exact_mod_cast h0
    push_cast at this
    exact this
  rw [abs_le]
  constructor
  · have : Real.logb 2 ((height x : ℝ))⁻¹ ≤ Real.logb 2 |(x : ℝ)| :=
      (Real.logb_le_logb (by norm_num) (inv_pos.2 hH) hx').2 h2
    rw [Real.logb_inv] at this
    have h3 : Real.logb 2 (height x : ℝ) ≤ r := (Real.logb_le_iff_le_rpow (by norm_num) hH).2 h
    linarith
  · exact (Real.logb_le_iff_le_rpow (by norm_num) hx').2 (h1.trans h)

/-- For a sequence satisfying `Gd`, the normalized logarithms `lr` converge along `𝓤` to its rate
(compactness, replacing (E2)–(E3)). -/
theorem Gd.tendsto {x : ℕ → ℚ} (hx : Gd sys x) : Tendsto (lr sys x) 𝓤 (𝓝 (rate sys x)) := by
  obtain ⟨⟨C, hC⟩, hne⟩ := hx
  refine tendsto_nhds_limUnder (exists_tendsto_of_bdd (C := C) ?_)
  refine (hC.and hne).mono fun i ⟨h1, h2⟩ => ?_
  have := abs_logb_le h2 h1
  unfold lr
  rw [abs_div, abs_of_pos (k_pos i), div_le_iff₀ (k_pos i)]
  exact this

/-- A limit along `𝓤` identifies the rate. -/
theorem rate_eq {x : ℕ → ℚ} {a : ℝ} (h : Tendsto (lr sys x) 𝓤 (𝓝 a)) : rate sys x = a :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨a, h⟩) h

/-- The rate only depends on the germ along `𝓤`. -/
theorem rate_congr {x y : ℕ → ℚ} (h : x =ᶠ[𝓤] y) : rate sys x = rate sys y := by
  unfold rate limUnder
  congr 1
  exact Filter.map_congr (h.mono fun i hi => by simp [lr, hi])

/-! ### Heights -/

/-- Exponentially bounded heights only depend on the germ. -/
theorem HB.congr {x y : ℕ → ℚ} (hx : HB sys x) (h : x =ᶠ[𝓤] y) : HB sys y := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, (hC.and h).mono fun i ⟨h1, h2⟩ => by rwa [← h2]⟩

/-- A number `A ≥ 1` is at most `2^{log₂ A · k}` since `k ≥ 1`: fixed constants are absorbed into
the exponential bounds of Lemmas 9.2(d) and 9.4(e). -/
theorem le_two_rpow_k {A : ℝ} (hA : 1 ≤ A) (i : ℕ) :
    A ≤ (2 : ℝ) ^ (Real.logb 2 A * (sys.k i : ℝ)) := by
  have h0 : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) hA
  calc A = (2 : ℝ) ^ (Real.logb 2 A) := (Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith)).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_right h0 (one_le_k i))

/-- Constants have exponentially bounded heights. -/
theorem HB_const (c : ℚ) : HB sys (fun _ => c) :=
  ⟨Real.logb 2 (height c), Eventually.of_forall fun i =>
    le_two_rpow_k (by exact_mod_cast one_le_height c) i⟩

/-- Lemma 9.4(e) for products. -/
theorem HB.mul {x y : ℕ → ℚ} (hx : HB sys x) (hy : HB sys y) : HB sys (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨C', hC'⟩ := hy
  refine ⟨C + C', (hC.and hC').mono fun i ⟨h1, h2⟩ => ?_⟩
  calc (height ((x * y) i) : ℝ) ≤ (height (x i) : ℝ) * height (y i) := by
        exact_mod_cast height_mul_le _ _
    _ ≤ (2 : ℝ) ^ (C * (sys.k i : ℝ)) * (2 : ℝ) ^ (C' * (sys.k i : ℝ)) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by norm_num), add_mul]

/-- Lemma 9.4(e) for inverses. -/
theorem HB.inv {x : ℕ → ℚ} (hx : HB sys x) : HB sys x⁻¹ := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i h => by simpa [height_inv] using h⟩

/-- Lemma 9.4(e) for quotients. -/
theorem HB.div {x y : ℕ → ℚ} (hx : HB sys x) (hy : HB sys y) : HB sys (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Lemma 9.4(e) for negatives. -/
theorem HB.neg {x : ℕ → ℚ} (hx : HB sys x) : HB sys (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, hC.mono fun i h => by simpa [height_neg] using h⟩

/-- Lemma 9.4(e) for sums. -/
theorem HB.add {x y : ℕ → ℚ} (hx : HB sys x) (hy : HB sys y) : HB sys (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨C', hC'⟩ := hy
  refine ⟨C + C' + 1, (hC.and hC').mono fun i ⟨h1, h2⟩ => ?_⟩
  have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (sys.k i : ℝ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_le_k i)
  calc (height ((x + y) i) : ℝ) ≤ 2 * (height (x i) : ℝ) * height (y i) := by
        exact_mod_cast height_add_le _ _
    _ ≤ (2 : ℝ) ^ (sys.k i : ℝ) * (2 : ℝ) ^ (C * (sys.k i : ℝ)) *
          (2 : ℝ) ^ (C' * (sys.k i : ℝ)) := by
        gcongr
    _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        ring_nf

/-- Lemma 9.4(e) for differences. -/
theorem HB.sub {x y : ℕ → ℚ} (hx : HB sys x) (hy : HB sys y) : HB sys (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

/-- Lemma 9.4(e) for finite sums. -/
theorem HB_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℚ) (hf : ∀ x ∈ s, HB sys (f x)) :
    HB sys (fun i => ∑ x ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HB_const (sys := sys) 0
  | insert a s ha ih =>
    have := (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    refine this.congr (Eventually.of_forall fun i => ?_)
    simp [Finset.sum_insert ha]

/-- Lemma 9.2(d): monomials have exponentially bounded heights. -/
theorem HB_mon (g : ℕ →₀ ℤ) : HB sys (mon sys g) :=
  ⟨monC sys g, Eventually.of_forall fun i => height_mon g i⟩

/-- (S2): coordinates have exponentially bounded heights. -/
theorem HB_Y (ι : Fin (sys.m + 1)) : HB sys (fun i => sys.Y i ι) :=
  ⟨sys.C₀, Eventually.of_forall fun i => sys.S2Y i ι⟩

/-! ### Rates -/

/-- Products of sequences with a rate have a rate. -/
theorem Gd.mul {x y : ℕ → ℚ} (hx : Gd sys x) (hy : Gd sys y) : Gd sys (x * y) :=
  ⟨hx.1.mul hy.1, (hx.2.and hy.2).mono fun _ ⟨h1, h2⟩ => mul_ne_zero h1 h2⟩

/-- Inverses of sequences with a rate have a rate. -/
theorem Gd.inv {x : ℕ → ℚ} (hx : Gd sys x) : Gd sys x⁻¹ :=
  ⟨hx.1.inv, hx.2.mono fun _ h => inv_ne_zero h⟩

/-- Quotients of sequences with a rate have a rate. -/
theorem Gd.div {x y : ℕ → ℚ} (hx : Gd sys x) (hy : Gd sys y) : Gd sys (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Monomials have a rate. -/
theorem Gd_mon (g : ℕ →₀ ℤ) : Gd sys (mon sys g) :=
  ⟨HB_mon g, Eventually.of_forall fun i => mon_ne_zero g i⟩

/-- The normalized logarithm of a product, at an index where both factors are nonzero. -/
theorem lr_mul {x y : ℕ → ℚ} {i : ℕ} (hx : x i ≠ 0) (hy : y i ≠ 0) :
    lr sys (x * y) i = lr sys x i + lr sys y i := by
  unfold lr
  rw [Pi.mul_apply, Rat.cast_mul, abs_mul, Real.logb_mul (by positivity) (by positivity),
    add_div]

/-- Rates add under products (Lemma 9.2(c), Lemma 9.5(b)). -/
theorem rate_mul {x y : ℕ → ℚ} (hx : Gd sys x) (hy : Gd sys y) :
    rate sys (x * y) = rate sys x + rate sys y := by
  refine rate_eq ((hx.tendsto.add hy.tendsto).congr' ?_)
  exact (hx.2.and hy.2).mono fun i ⟨h1, h2⟩ => (lr_mul h1 h2).symm

/-- The rate of an inverse. -/
theorem rate_inv {x : ℕ → ℚ} (hx : Gd sys x) : rate sys x⁻¹ = -rate sys x := by
  refine rate_eq (hx.tendsto.neg.congr' (Eventually.of_forall fun i => ?_))
  simp [lr, Real.logb_inv, neg_div]

/-- The rate of a quotient. -/
theorem rate_div {x y : ℕ → ℚ} (hx : Gd sys x) (hy : Gd sys y) :
    rate sys (x / y) = rate sys x - rate sys y := by
  rw [div_eq_mul_inv, rate_mul hx hy.inv, rate_inv hy, sub_eq_add_neg]

/-- Rates are monotone: `|x| ≤ c 2^{t k} |y|` `𝓤`-almost always gives `rate x ≤ t + rate y`.
This is how (S3) gives (9.2) and how (9.5) and the upper bound in Lemma 9.5(a) are obtained. -/
theorem rate_le {x y : ℕ → ℚ} (hx : Gd sys x) (hy : Gd sys y) {c t : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in 𝓤, |(x i : ℝ)| ≤ c * (2 : ℝ) ^ (t * (sys.k i : ℝ)) * |(y i : ℝ)|) :
    rate sys x ≤ t + rate sys y := by
  have hlim : Tendsto (fun i => Real.logb 2 c / (sys.k i : ℝ) + t + lr sys y i) 𝓤
      (𝓝 (0 + t + rate sys y)) :=
    (((tendsto_k_U sys).const_div_atTop _).add tendsto_const_nhds).add hy.tendsto
  rw [zero_add] at hlim
  refine le_of_tendsto_of_tendsto hx.tendsto hlim ?_
  refine (h.and (hx.2.and hy.2)).mono fun i ⟨hi, hx0, hy0⟩ => ?_
  have hx' : (0 : ℝ) < |(x i : ℝ)| := abs_pos.2 (by exact_mod_cast hx0)
  have hy' : (0 : ℝ) < |(y i : ℝ)| := abs_pos.2 (by exact_mod_cast hy0)
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) hx' (by positivity)).2 hi
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
    (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  unfold lr
  rw [div_le_iff₀ (k_pos i)]
  have hk := k_pos (sys := sys) i
  rw [add_mul, add_mul, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne']
  linarith

/-- A sequence that is `𝓤`-almost always a fixed nonzero constant has rate `0`, since
`k_i → ∞`. -/
theorem rate_const_of_ev {x : ℕ → ℚ} {u : ℚ} (h : ∀ᶠ i in 𝓤, x i = u) :
    rate sys x = 0 := by
  refine rate_eq (((tendsto_k_U sys).const_div_atTop (Real.logb 2 |(u : ℝ)|)).congr' ?_)
  exact h.mono fun i hi => by simp [lr, hi]

/-! ### The rates `ρ` of monomials (Lemma 9.2(c)) -/

variable (sys) in
/-- `ρ(μ)` for the monomial `μ = ∏_j M_j^{g_j}` (Lemma 9.2(c)). -/
noncomputable def ρ (g : ℕ →₀ ℤ) : ℝ := rate sys (mon sys g)

/-- The normalized logarithms of a monomial converge to its rate. -/
theorem tendsto_ρ (g : ℕ →₀ ℤ) : Tendsto (lr sys (mon sys g)) 𝓤 (𝓝 (ρ sys g)) :=
  (Gd_mon g).tendsto

/-- The monomial of a sum, as functions. -/
theorem mon_add_fun (g g' : ℕ →₀ ℤ) : mon sys (g + g') = mon sys g * mon sys g' :=
  funext fun i => mon_add g g' i

/-- `ρ` is a homomorphism (Lemma 9.2(c)). -/
theorem ρ_add (g g' : ℕ →₀ ℤ) : ρ sys (g + g') = ρ sys g + ρ sys g' := by
  unfold ρ
  rw [mon_add_fun, rate_mul (Gd_mon g) (Gd_mon g')]

/-- `ρ` vanishes on constant monomials (Lemma 9.2(c)). -/
theorem ρ_of_mem_Kc {g : ℕ →₀ ℤ} (hg : g ∈ Kc sys) : ρ sys g = 0 := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨i, hi⟩ := hu.exists
  exact rate_const_of_ev hu

/-- `ρ` is constant on classes, so it induces `ρ : Γ → ℝ` (Lemma 9.2(c)). -/
theorem ρ_eq_of_sub_mem {g g' : ℕ →₀ ℤ} (h : g - g' ∈ Kc sys) : ρ sys g = ρ sys g' := by
  have := ρ_add (sys := sys) (g - g') g'
  rw [sub_add_cancel, ρ_of_mem_Kc h, zero_add] at this
  exact this

/-! ### Monomial sums (Lemma 9.4) -/

/-- Coefficient families: `P g` is the coefficient of the monomial with exponent `g`. -/
abbrev Fm := (ℕ →₀ ℤ) →₀ ℚ

variable (sys) in
/-- The value `∑_g P g ∏_j (Mt i j)^{g_j}` of a coefficient family, with the truncated multipliers
`Mt`: an element of `ℛ` (Lemma 9.4). -/
noncomputable def evF (P : Fm) : ℕ → ℚ := Finsupp.linearCombination ℚ (fun g i => mon sys g i) P

/-- Pointwise value of a linear combination of sequences. -/
theorem linearCombination_apply_pt {w : (ℕ →₀ ℤ) → ℕ → ℚ} (P : Fm) (i : ℕ) :
    Finsupp.linearCombination ℚ w P i = ∑ g ∈ P.support, P g * w g i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

/-- Unfolding `evF` as a finite sum. -/
theorem evF_apply (P : Fm) (i : ℕ) : evF sys P i = ∑ g ∈ P.support, P g * mon sys g i :=
  linearCombination_apply_pt P i

/-- `evF` is additive. -/
theorem evF_add (P Q : Fm) (i : ℕ) : evF sys (P + Q) i = evF sys P i + evF sys Q i := by
  simp [evF, map_add]

/-- `evF` commutes with differences. -/
theorem evF_sub (P Q : Fm) (i : ℕ) : evF sys (P - Q) i = evF sys P i - evF sys Q i := by
  simp [evF, map_sub]

/-- `evF` commutes with finite sums. -/
theorem evF_sum {α : Type*} (s : Finset α) (P : α → Fm) (i : ℕ) :
    evF sys (∑ x ∈ s, P x) i = ∑ x ∈ s, evF sys (P x) i := by
  simp [evF, map_sum, Finset.sum_apply]

/-- The value of a single term. -/
theorem evF_single (g : ℕ →₀ ℤ) (c : ℚ) (i : ℕ) :
    evF sys (Finsupp.single g c) i = c * mon sys g i := by
  simp [evF]

/-- Multiplying an element of `ℛ` by the monomial `∏ M_j^{δ_j}` shifts its exponents. -/
noncomputable def shift (δ : ℕ →₀ ℤ) (P : Fm) : Fm := Finsupp.mapDomain (δ + ·) P

/-- Shifting the exponents by `δ` multiplies the value by the monomial of `δ`. -/
theorem evF_shift (δ : ℕ →₀ ℤ) (P : Fm) (i : ℕ) :
    evF sys (shift δ P) i = mon sys δ i * evF sys P i := by
  unfold evF shift
  rw [Finsupp.linearCombination_mapDomain, linearCombination_apply_pt,
    linearCombination_apply_pt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Function.comp_apply, mon_add]
  ring

/-- The exponents of a shift are the shifted exponents. -/
theorem support_shift (δ : ℕ →₀ ℤ) (P : Fm) :
    (shift δ P).support ⊆ P.support.image (δ + ·) := by
  classical
  exact Finsupp.mapDomain_support

/-- Lemma 9.4(e) for elements of `ℛ`: exponentially bounded heights. -/
theorem HB_evF (P : Fm) : HB sys (evF sys P) := by
  have := HB_sum (sys := sys) P.support (fun g i => P g * mon sys g i)
    fun g _ => (HB_const (P g)).mul (HB_mon g)
  exact this.congr (Eventually.of_forall fun i => (evF_apply P i).symm)

variable (sys) in
/-- A finite set of exponents with pairwise distinct classes. -/
def ReducedSet (s : Finset (ℕ →₀ ℤ)) : Prop :=
  ∀ g ∈ s, ∀ g' ∈ s, g ≠ g' → g - g' ∉ Kc sys

variable (sys) in
/-- A reduced representation: the exponents have pairwise distinct classes, as in
Lemma 9.4(a). -/
def Reduced (P : Fm) : Prop := ReducedSet sys P.support

/-- Subsets of reduced sets are reduced. -/
theorem ReducedSet.mono {s t : Finset (ℕ →₀ ℤ)} (h : ReducedSet sys t) (hst : s ⊆ t) :
    ReducedSet sys s := fun g hg g' hg' hne => h g (hst hg) g' (hst hg') hne

/-- Lemma 9.4(a): every element of `ℛ` has a reduced representation (collect the terms within
each class, using that a monomial of the same class is a constant times the other). -/
theorem exists_reduced (P : Fm) :
    ∃ P' : Fm, Reduced sys P' ∧ ∀ᶠ i in 𝓤, evF sys P' i = evF sys P i := by
  classical
  induction P using Finsupp.induction with
  | zero => exact ⟨0, by simp [Reduced, ReducedSet], Eventually.of_forall fun i => rfl⟩
  | single_add a b f _ _ ih =>
    obtain ⟨f', hf'red, hf'ev⟩ := ih
    by_cases hex : ∃ g' ∈ f'.support, a - g' ∈ Kc sys
    · obtain ⟨g', hg', hag'⟩ := hex
      obtain ⟨u, hu⟩ := hag'
      refine ⟨f' + Finsupp.single g' (b * u), hf'red.mono ?_, (hu.and hf'ev).mono
        fun i ⟨h1, h2⟩ => ?_⟩
      · refine Finsupp.support_add.trans ?_
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hx
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
          exact hg'
      · rw [evF_add, evF_add, evF_single, evF_single, h2, ← h1, mon_sub]
        have := mon_ne_zero (sys := sys) g' i
        field_simp
        ring
    · push Not at hex
      refine ⟨f' + Finsupp.single a b, ?_, hf'ev.mono fun i h => ?_⟩
      · have hsub : (f' + Finsupp.single a b).support ⊆ insert a f'.support := by
          refine Finsupp.support_add.trans ?_
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact Finset.mem_insert_of_mem hx
          · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
            exact Finset.mem_insert_self _ _
        refine ReducedSet.mono ?_ hsub
        intro g hg g' hg' hne
        rcases Finset.mem_insert.1 hg with rfl | hg1
        · rcases Finset.mem_insert.1 hg' with rfl | hg'
          · exact absurd rfl hne
          · exact hex g' hg'
        · rcases Finset.mem_insert.1 hg' with rfl | hg2'
          · intro hmem
            apply hex g hg1
            have := (Kc sys).neg_mem hmem
            rwa [neg_sub] at this
          · exact hf'red g hg1 g' hg2' hne
      · rw [evF_add, evF_add, h, add_comm]

/-- Lemma 9.4(b) (from Lemma 9.3): a nonzero reduced monomial sum is `𝓤`-almost always nonzero. -/
theorem evF_ne_zero (hSU : SUnitFiniteness) {P : Fm} (hP : Reduced sys P) (hP0 : P ≠ 0) :
    ∀ᶠ i in 𝓤, evF sys P i ≠ 0 := by
  have := indep (sys := sys) hSU P.support id hP (fun g => P g)
    (fun g hg => Finsupp.mem_support_iff.1 hg) (Finsupp.support_nonempty_iff.2 hP0)
  exact this.mono fun i hi => by rwa [evF_apply]

/-- Lemma 9.4(e) and Lemma 9.3: a nonzero reduced element of `ℛ` has a rate. -/
theorem Gd_evF (hSU : SUnitFiniteness) {P : Fm} (hP : Reduced sys P) (hP0 : P ≠ 0) :
    Gd sys (evF sys P) :=
  ⟨HB_evF P, evF_ne_zero hSU hP hP0⟩

/-- Comparison of two positive reals through their logarithms. -/
theorem le_two_rpow_mul_of_logb {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.logb 2 x - Real.logb 2 y ≤ t) : x ≤ (2 : ℝ) ^ t * y := by
  calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ (t + Real.logb 2 y) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (2 : ℝ) ^ t * y := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- The product formula (3.1) with real casts: `|u| ∏_{p ∈ S} |u|_p = 1` for `u ∈ U_S^+`. -/
theorem sunit_prod_real (hS : ∀ p ∈ S, p.Prime) {u : ℚ} (hu : IsSUnit S u) :
    |(u : ℝ)| * ∏ p ∈ S, ((padicNorm p u : ℚ) : ℝ) = 1 := by
  have := hu.abs_mul_prod_padicNorm hS
  have h2 : ((|u| * ∏ p ∈ S, padicNorm p u : ℚ) : ℝ) = 1 := by rw [this]; simp
  push_cast at h2
  exact h2

/-- Lemma 9.5(a): the rate of a nonzero reduced monomial sum is the largest `ρ` of its
exponents. The upper bound holds since one term dominates the sum `𝓤`-almost always; for the
lower bound, if the sum were exponentially smaller than its largest term, the vectors of its
monomials would satisfy (3.2) for the coordinate forms at `p ∈ S` and, at `∞`, the coordinate
forms with one replaced by the sum; Corollary 3.4 then gives a linear relation among the
monomials, contradicting Lemma 9.3. -/
theorem rate_reduced (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (hS : ∀ p ∈ S, p.Prime) {P : Fm} (hP : Reduced sys P) (hP0 : P ≠ 0) :
    ∃ g₀ ∈ P.support, rate sys (evF sys P) = ρ sys g₀ ∧ ∀ g ∈ P.support, ρ sys g ≤ ρ sys g₀ := by
  classical
  set s := P.support with hs_def
  have hsne : s.Nonempty := Finsupp.support_nonempty_iff.2 hP0
  obtain ⟨g₀, hg₀, hmax⟩ := s.exists_max_image (ρ sys) hsne
  refine ⟨g₀, hg₀, ?_, hmax⟩
  have hGd := Gd_evF hSU hP hP0
  have hcoef : ∀ g ∈ s, P g ≠ 0 := fun g hg => Finsupp.mem_support_iff.1 hg
  -- the upper bound
  have hupper : rate sys (evF sys P) ≤ ρ sys g₀ := by
    obtain ⟨g₁, hg₁, hdom⟩ := exists_dom_term s (fun g i => P g * mon sys g i)
      ((evF_ne_zero hSU hP hP0).mono fun i hi => by rwa [evF_apply] at hi)
    have hc : (0 : ℝ) < (s.card : ℝ) * |(P g₁ : ℝ)| :=
      mul_pos (by exact_mod_cast hsne.card_pos) (abs_pos.2 (by exact_mod_cast hcoef g₁ hg₁))
    have := rate_le hGd (Gd_mon (sys := sys) g₁) hc (t := 0) (hdom.mono fun i hi => by
      rw [evF_apply, ← hs_def]
      simp only [zero_mul, Real.rpow_zero, mul_one]
      push_cast
      have : ((|∑ g ∈ s, P g * mon sys g i| : ℚ) : ℝ) ≤
          (((s.card : ℚ) * |P g₁ * mon sys g₁ i| : ℚ) : ℝ) := by exact_mod_cast hi
      push_cast at this
      rw [abs_mul] at this
      linarith)
    rw [zero_add] at this
    exact this.trans (hmax g₁ hg₁)
  refine le_antisymm hupper (not_lt.1 fun hlt => ?_)
  -- the lower bound
  by_cases hcard : s.card = 1
  · obtain ⟨g', hg'⟩ := Finset.card_eq_one.1 hcard
    have hg0' : g₀ = g' := by rw [hg'] at hg₀; exact Finset.mem_singleton.1 hg₀
    subst hg0'
    have hc : (0 : ℝ) < |(((P g₀)⁻¹ : ℚ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast inv_ne_zero (hcoef g₀ hg₀))
    have := rate_le (Gd_mon (sys := sys) g₀) hGd hc (t := 0)
      (Eventually.of_forall fun i => by
        rw [evF_apply, ← hs_def, hg', Finset.sum_singleton]
        simp only [zero_mul, Real.rpow_zero, mul_one]
        push_cast
        rw [abs_mul, ← mul_assoc, ← abs_mul, inv_mul_cancel₀ (by exact_mod_cast hcoef g₀ hg₀),
          abs_one, one_mul])
    rw [zero_add] at this
    exact absurd hlt (not_lt.2 this)
  have hcard2 : 2 ≤ s.card := by
    have := hsne.card_pos
    omega
  set δ := (ρ sys g₀ - rate sys (evF sys P)) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  -- `|P(i)| ≤ 2^{-δ k_i} μ_{g₀}(i)` for `𝓤`-almost every `i`
  have hsmall : ∀ᶠ i in 𝓤, |(evF sys P i : ℝ)| ≤ (2 : ℝ) ^ (-δ * (sys.k i : ℝ)) *
      (mon sys g₀ i : ℝ) := by
    have h1 := hGd.tendsto.eventually_lt_const
      (show rate sys (evF sys P) < rate sys (evF sys P) + δ by linarith)
    have h2 := (tendsto_ρ (sys := sys) g₀).eventually_const_lt
      (show ρ sys g₀ - δ < ρ sys g₀ by linarith)
    refine (h1.and (h2.and hGd.2)).mono fun i ⟨hi1, hi2, hi3⟩ => ?_
    have hk := k_pos (sys := sys) i
    unfold lr at hi1 hi2
    rw [div_lt_iff₀ hk] at hi1
    rw [lt_div_iff₀ hk] at hi2
    have hm : (0 : ℝ) < (mon sys g₀ i : ℝ) := by exact_mod_cast mon_pos g₀ i
    rw [abs_of_pos hm] at hi2
    refine le_two_rpow_mul_of_logb (abs_pos.2 (by exact_mod_cast hi3)) hm ?_
    have : δ * 3 = ρ sys g₀ - rate sys (evF sys P) := by rw [hδ]; ring
    nlinarith
  -- the vectors of monomials and the forms
  let κ := ↥s
  let x₀ : κ := ⟨g₀, hg₀⟩
  let z : ℕ → κ → ℚ := fun i x => mon sys x.1 i
  let L₀ : κ → κ → ℚ := fun x y => if x = x₀ then P y.1 else if x = y then 1 else 0
  let L : ℕ → κ → κ → ℚ := fun _ x y => if x = y then 1 else 0
  have hκ : 2 ≤ Fintype.card κ := by rw [Fintype.card_coe]; exact hcard2
  set C := ∑ g ∈ s, monC sys g + 1 with hC
  have hCpos : 0 < C := by
    have := Finset.sum_nonneg fun g (_ : g ∈ s) => monC_nonneg (sys := sys) g
    rw [hC]; linarith
  have hL0 : ∀ i x, ∑ y, L₀ x y * z i y = if x = x₀ then evF sys P i else z i x := by
    intro i x
    by_cases hx : x = x₀
    · simp only [L₀, hx, ↓reduceIte, evF_apply, z]
      exact Finset.sum_coe_sort s (fun g => P g * mon sys g i)
    · simp only [L₀, hx, ↓reduceIte, z, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp
  have hL : ∀ i q x, ∑ y, L q x y * z i y = z i x := by
    intro i q x
    simp only [L, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  have hz : ∀ᶠ i in 𝓤, z i ≠ 0 ∧ (∀ x, IsSInt S (z i x)) ∧
      (∏ x, |((∑ y, L₀ x y * z i y : ℚ) : ℝ)|) *
          ∏ p ∈ S, ∏ x, ((padicNorm p (∑ y, L p x y * z i y) : ℚ) : ℝ) ≤
        (∏ x, (height (z i x) : ℝ)) ^ (-(δ / C)) := by
    refine hsmall.mono fun i hi => ?_
    have hprodS : ∀ x : κ, |((z i x : ℚ) : ℝ)| * ∏ q ∈ S, ((padicNorm q (z i x) : ℚ) : ℝ) = 1 :=
      fun x => sunit_prod_real hS (mon_isSUnit x.1 i)
    refine ⟨fun h0 => mon_ne_zero (sys := sys) g₀ i (congrFun h0 x₀), fun x =>
      (mon_isSUnit x.1 i).isSInt, ?_⟩
    simp only [hL0, hL]
    rw [prod_places]
    rw [Fintype.prod_eq_mul_prod_compl x₀]
    have hrest : ∏ x ∈ ({x₀} : Finset κ)ᶜ, (|(((if x = x₀ then evF sys P i else z i x) : ℚ) : ℝ)| *
        ∏ q ∈ S, ((padicNorm q (z i x) : ℚ) : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      rw [Finset.mem_compl, Finset.mem_singleton] at hx
      simp only [hx, ↓reduceIte]
      exact hprodS x
    rw [hrest, mul_one]
    simp only [↓reduceIte]
    have hm : (0 : ℝ) < (mon sys g₀ i : ℝ) := by exact_mod_cast mon_pos g₀ i
    have hprod0 := hprodS x₀
    simp only [z, x₀] at hprod0
    rw [abs_of_pos hm] at hprod0
    -- the height of `z(i)`
    have hH : (∏ x : κ, (height (z i x) : ℝ)) ≤ (2 : ℝ) ^ (C * (sys.k i : ℝ)) := by
      calc (∏ x : κ, (height (z i x) : ℝ)) = ∏ g ∈ s, (height (mon sys g i) : ℝ) :=
            Finset.prod_coe_sort s (fun g => (height (mon sys g i) : ℝ))
        _ ≤ ∏ g ∈ s, (2 : ℝ) ^ (monC sys g * (sys.k i : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun g _ => height_mon g i
        _ = (2 : ℝ) ^ ((∑ g ∈ s, monC sys g) * (sys.k i : ℝ)) := by
            rw [← Real.rpow_sum_of_pos (by norm_num), Finset.sum_mul]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (k_pos i).le)
    have hH1 : (1 : ℝ) ≤ ∏ x : κ, (height (z i x) : ℝ) :=
      Finset.one_le_prod₀ fun x _ => by exact_mod_cast one_le_height _
    calc |(evF sys P i : ℝ)| * ∏ q ∈ S, ((padicNorm q (z i x₀) : ℚ) : ℝ)
        ≤ (2 : ℝ) ^ (-δ * (sys.k i : ℝ)) * (mon sys g₀ i : ℝ) *
            ∏ q ∈ S, ((padicNorm q (z i x₀) : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_right hi
            (Finset.prod_nonneg fun q _ => by exact_mod_cast padicNorm.nonneg _)
      _ = (2 : ℝ) ^ (-δ * (sys.k i : ℝ)) := by
          rw [mul_assoc]
          simp only [z, x₀]
          rw [hprod0, mul_one]
      _ = ((2 : ℝ) ^ (C * (sys.k i : ℝ))) ^ (-(δ / C)) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          field_simp
      _ ≤ (∏ x : κ, (height (z i x) : ℝ)) ^ (-(δ / C)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hH
            (neg_nonpos.2 (div_pos hδpos hCpos).le)
  -- `a` gives a relation among the monomials, against Lemma 9.3
  obtain ⟨a, ha0, ha⟩ := subspace_U hST hS hκ L₀ L
    (li_special x₀ (fun y => P y.1) (hcoef g₀ hg₀)) (fun _ _ => li_coord κ)
    (div_pos hδpos hCpos) z hz
  have hsub : ReducedSet sys s := hP
  set s' := (Finset.univ : Finset κ).filter (fun x => a x ≠ 0)
  have hs'ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact ha0 (funext fun x => by simpa using hemp (Finset.mem_univ x))
  have hind := indep (sys := sys) hSU s' (fun x => x.1)
    (fun x _ y _ hxy => hsub x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h))) a
    (fun x hx => (Finset.mem_filter.1 hx).2) hs'ne
  obtain ⟨i, hi1, hi2⟩ := (ha.and hind).exists
  apply hi2
  rw [Finset.sum_filter_of_ne (fun x _ h => left_ne_zero_of_mul h)]
  exact hi1

end Ns

end CycleProductsFactorComplexityAffineWalks
