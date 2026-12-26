/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyList

/-!
# The conditions of a system at one scale (Proposition 8.2, second part)

For one scale with `N` groups (all starting before `T - k`): integrality of the coordinates, (S2)
for the coordinates with the constant `C₀` of `coordExp` (it does not depend on `N`) and for the
multipliers, (S4) and (S5), all in the form used by `system_of_scales` in `SyAssembly`. The
estimates behind (S3) (Lemma 7.2) are in `SyGroups` and `SyAssembly`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v} [DecidableEq E] {G : SlopeGraph.{u, v} V E} {b : E → ℚ}
  {wv : V} {B B₁ η : ℝ} {h β β' L D : ℕ} {W : List E}
  {x : ℕ → ℚ} {n k ℓ : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

open FG

/-- `δ ≥ 1`. -/
theorem delta_pos (N P : ℕ) : 0 < G.delta b W x k ℓ N P := by
  unfold delta
  refine Nat.mul_pos (Rat.den_pos _) (prod_pos fun τ _ => Nat.mul_pos (Rat.den_pos _)
    (Rat.den_pos _))

/-- The denominators entering `δ` divide it. -/
theorem den_dvd_delta (N P : ℕ) {τ : ℕ} (hτ : τ < P) :
    (x 0).den ∣ G.delta b W x k ℓ N P ∧ (G.tripAt b W k ℓ N τ).2.1.den ∣ G.delta b W x k ℓ N P ∧
      (G.tripAt b W k ℓ N τ).2.2.den ∣ G.delta b W x k ℓ N P := by
  have hd := dvd_prod_of_mem (fun τ => (G.tripAt b W k ℓ N τ).2.1.den *
    (G.tripAt b W k ℓ N τ).2.2.den) (mem_range.2 hτ)
  refine ⟨dvd_mul_right _ _, ?_, ?_⟩
  · exact dvd_trans (dvd_mul_right _ _) (dvd_trans hd (dvd_mul_left _ _))
  · exact dvd_trans (dvd_mul_left _ _) (dvd_trans hd (dvd_mul_left _ _))

/-- The denominator of `x_0` divides `δ`. -/
theorem den_dvd_delta_x0 (N P : ℕ) : (x 0).den ∣ G.delta b W x k ℓ N P :=
  dvd_mul_right _ _

/-- Integrality of the coordinates (Proposition 8.2): `Y_ι ∈ ℤ_S` for `ι ≤ 2P`. -/
theorem coord_sint (hg : GlobalOK G wv b S lam cg Cg h) (N P : ℕ) {ι : ℕ} (hι : ι ≤ 2 * P) :
    IsSInt S (G.coord b W x k ℓ N P ι) := by
  unfold coord
  split_ifs with h0 h1
  · obtain ⟨z, hz⟩ := exists_int_of_den_dvd
      (den_dvd_delta_x0 (G := G) (b := b) (W := W) (x := x) (k := k) (ℓ := ℓ) N P)
    rw [mul_sub, hz]
    exact (isSInt_intCast z).sub ((isSInt_natCast _).mul
      (isSInt_branchConst hg.slope_unit hg.b_int _))
  all_goals
    first
    | (have hτ : (ι - 1) / 2 < P := by omega
       obtain ⟨-, hd1, hd2⟩ := den_dvd_delta (G := G) (b := b) (W := W) (x := x) (k := k)
         (ℓ := ℓ) N P hτ
       rcases tripAt_cases (G := G) (b := b) (W := W) (k := k) (ℓ := ℓ) (N := N)
         ((ι - 1) / 2) with he | ⟨j, -, he⟩
       · rw [he]; simpa using isSInt_intCast (S := S) 0
       · rw [he] at hd1 hd2 ⊢
         exact (isSInt_triple hg _ hd1 hd2).1)
    | (have hτ : (ι - 2) / 2 < P := by omega
       obtain ⟨-, hd1, hd2⟩ := den_dvd_delta (G := G) (b := b) (W := W) (x := x) (k := k)
         (ℓ := ℓ) N P hτ
       rcases tripAt_cases (G := G) (b := b) (W := W) (k := k) (ℓ := ℓ) (N := N)
         ((ι - 2) / 2) with he | ⟨j, -, he⟩
       · rw [he]; simpa using isSInt_intCast (S := S) 0
       · rw [he] at hd1 hd2 ⊢
         exact (isSInt_triple hg _ hd1 hd2).2)

/-- The height bounds of the list entries (Lemma 6.5(b), including the padding entries). -/
theorem ScaleOK.tripAt_height (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {N : ℕ} (hN : ∀ j < N, gt W k ℓ j < W.length - k)
    (τ : ℕ) :
    (height (G.tripAt b W k ℓ N τ).1 : ℝ) ≤
        4 * (h : ℝ) ^ (2 * (L * k + β * ℓ)) * (2 : ℝ) ^ (η * n / 4) ∧
      (height (G.tripAt b W k ℓ N τ).2.1 : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) ∧
      (height (G.tripAt b W k ℓ N τ).2.2 : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) := by
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ (η * n / 4) :=
    Real.one_le_rpow (by norm_num) (by have := hs.large; linarith)
  have hh1 : (1 : ℝ) ≤ (h : ℝ) ^ (2 * (L * k + β * ℓ)) :=
    one_le_pow₀ (by exact_mod_cast hg.one_le_h)
  rcases tripAt_cases (G := G) (b := b) (W := W) (k := k) (ℓ := ℓ) (N := N) τ with he | ⟨j, hj, he⟩
  · rw [he]
    simp only [height_zero, Nat.cast_one]
    refine ⟨by nlinarith, by linarith, by linarith⟩
  · rw [he]
    have hQ := hs.height_triple_Q hg (hN j hj)
    exact ⟨hs.height_triple_R hg (hN j hj), hQ.1, hQ.2⟩

/-- The size of `δ`: `δ ≤ 2^{Bn + 2P(1 + ηn/4)}`. -/
theorem ScaleOK.delta_le (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {N : ℕ} (hN : ∀ j < N, gt W k ℓ j < W.length - k)
    (P : ℕ) :
    (G.delta b W x k ℓ N P : ℝ) ≤ (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4)) := by
  have hX : ∀ τ ∈ range P, (((G.tripAt b W k ℓ N τ).2.1.den *
      (G.tripAt b W k ℓ N τ).2.2.den : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (1 + η * n / 4)) := by
    intro τ _
    obtain ⟨-, h1, h2⟩ := hs.tripAt_height hg hN τ
    have d1 : ((G.tripAt b W k ℓ N τ).2.1.den : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) :=
      le_trans (by exact_mod_cast den_le_height _) h1
    have d2 : ((G.tripAt b W k ℓ N τ).2.2.den : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) :=
      le_trans (by exact_mod_cast den_le_height _) h2
    have e : (2 : ℝ) ^ (2 * (1 + η * n / 4)) =
        (2 * (2 : ℝ) ^ (η * n / 4)) * (2 * (2 : ℝ) ^ (η * n / 4)) := by
      rw [show 2 * (1 + η * n / 4) = 1 + η * n / 4 + (1 + η * n / 4) by ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e]; push_cast
    exact mul_le_mul d1 d2 (by positivity) (by positivity)
  have hprod := prod_le_prod₀ (fun τ _ => by positivity) hX
  rw [prod_const, card_range] at hprod
  have hp : ((2 : ℝ) ^ (2 * (1 + η * n / 4))) ^ P = (2 : ℝ) ^ (2 * P * (1 + η * n / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  rw [hp] at hprod
  unfold delta
  push_cast
  rw [Real.rpow_add (by norm_num)]
  exact mul_le_mul (hs.R2 0 (Nat.zero_le _)).2 (by exact_mod_cast hprod) (by positivity)
    (by positivity)

/-- The constant `C₀` of (S2) (Proposition 8.2). -/
noncomputable def coordExp (B B₁ c0 : ℝ) (h β L P : ℕ) : ℝ :=
  2 * B + 3 * P + 3 + 2 * (B + B₁) + hlog h * c0 + 2 * hlog h * (L + β)

/-- `β ≥ 1`, since the final node is a mark. -/
theorem ScaleOK.one_le_β (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) : 1 ≤ β :=
  le_trans (card_pos.2 ⟨_, mem_filter.2 ⟨node_mem_facs (by have := hs.k_lt; omega),
    Or.inr rfl⟩⟩) hs.marks_le

/-- (S2) for the coordinates: `H(Y_ι) ≤ 2^{C₀ k}` for `ι ≤ 2P`, given `t_0 ≤ c_0 k`. -/
theorem ScaleOK.coord_height (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hη1 : η ≤ 1)
    {N : ℕ} (hN : ∀ j < N, gt W k ℓ j < W.length - k) {c0 : ℝ}
    (hc0 : (gt W k ℓ 0 : ℝ) ≤ c0 * k) (P : ℕ) {ι : ℕ} :
    (height (G.coord b W x k ℓ N P ι) : ℝ) ≤ (2 : ℝ) ^ (coordExp B B₁ c0 h β L P * k) := by
  have hδ := hs.delta_le hg hN P
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hs.one_le_k
  have hnk : (n : ℝ) ≤ 2 * k := by exact_mod_cast hs.n_le
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hη : 0 < η := by
    by_contra hcon; push Not at hcon
    have := hs.large; nlinarith
  have hh0 := hlog_nonneg hg.one_le_h
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hβ1 := hs.one_le_β
  have hℓk : (ℓ : ℝ) ≤ k := by
    have : ℓ ≤ k := by nlinarith [hs.two_βℓ]
    exact_mod_cast this
  have hηn : η * n / 4 ≤ k / 2 := by nlinarith
  -- `H(δ q) ≤ δ H(q)`
  have hmul : ∀ q : ℚ, (height ((G.delta b W x k ℓ N P : ℚ) * q) : ℝ) ≤
      (G.delta b W x k ℓ N P : ℝ) * height q := by
    intro q
    have := height_mul_le (G.delta b W x k ℓ N P : ℚ) q
    rw [height_natCast, max_eq_left (delta_pos N P)] at this
    exact_mod_cast this
  have hE : B * n + 2 * P * (1 + η * n / 4) ≤ (2 * B + 3 * P) * k := by nlinarith
  have hC : 0 ≤ hlog h * c0 := by
    have : (0 : ℝ) ≤ gt W k ℓ 0 := by positivity
    have : 0 ≤ c0 := by nlinarith
    positivity
  have hmono : ∀ {r s : ℝ}, r ≤ s → (2 : ℝ) ^ r ≤ (2 : ℝ) ^ s :=
    fun h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have hδ0 : (0 : ℝ) ≤ G.delta b W x k ℓ N P := by positivity
  unfold coord
  split_ifs with h0 h1
  · -- `Y_0`
    refine le_trans (hmul _) ?_
    have h2 : (height (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℝ) ≤
        2 * (2 : ℝ) ^ ((B + B₁) * n) * (2 : ℝ) ^ (hlog h * gt W k ℓ 0) := by
      have e1 : (height (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℝ) ≤
          2 * height (x 0) * height (G.branchConst b (W.take (gt W k ℓ 0))) := by
        exact_mod_cast height_sub_le _ _
      have e2 : (height (G.branchConst b (W.take (gt W k ℓ 0))) : ℝ) ≤
          (2 : ℝ) ^ (hlog h * gt W k ℓ 0) := by
        rw [← pow_eq_two_rpow hg.one_le_h]
        have := le_trans (height_branchConst_le hg.hh (W.take (gt W k ℓ 0)))
          (Nat.pow_le_pow_right hg.one_le_h (List.length_take_le _ _))
        exact_mod_cast this
      have := hs.height_x0 hB₁
      calc _ ≤ _ := e1
        _ ≤ _ := by gcongr
    calc (G.delta b W x k ℓ N P : ℝ) * height (x 0 - G.branchConst b (W.take (gt W k ℓ 0)))
        ≤ (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4)) *
          (2 * (2 : ℝ) ^ ((B + B₁) * n) * (2 : ℝ) ^ (hlog h * gt W k ℓ 0)) := by gcongr
      _ = (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4) + 1 + (B + B₁) * n +
          hlog h * gt W k ℓ 0) := by
          simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
      _ ≤ _ := by
          apply hmono
          unfold coordExp
          have : hlog h * gt W k ℓ 0 ≤ hlog h * c0 * k := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc0 hh0
          have : 0 ≤ 2 * hlog h * (L + β) * k := by positivity
          nlinarith
  · -- `Y_{2τ+1} = δ R_τ`
    refine le_trans (hmul _) ?_
    have hR := (hs.tripAt_height hg hN ((ι - 1) / 2)).1
    rw [pow_eq_two_rpow hg.one_le_h] at hR
    calc (G.delta b W x k ℓ N P : ℝ) * height (G.tripAt b W k ℓ N ((ι - 1) / 2)).1
        ≤ (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4)) *
          (4 * (2 : ℝ) ^ (hlog h * ((2 * (L * k + β * ℓ) : ℕ) : ℝ)) *
            (2 : ℝ) ^ (η * n / 4)) := by gcongr
      _ = (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4) + 2 +
          hlog h * ((2 * (L * k + β * ℓ) : ℕ) : ℝ) + η * n / 4) := by
          simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]; ring
      _ ≤ _ := by
          apply hmono
          unfold coordExp
          push_cast
          have : hlog h * (2 * (L * k + β * ℓ)) ≤ 2 * hlog h * (L + β) * k := by
            have : (β : ℝ) * ℓ ≤ β * k := by
              exact mul_le_mul_of_nonneg_left hℓk (by positivity)
            nlinarith
          have : 0 ≤ hlog h * c0 * k := by positivity
          have : 0 ≤ 2 * (B + B₁) * k := by positivity
          nlinarith
  · -- `Y_{2τ+2} = δ Q^out_τ`
    refine le_trans (hmul _) ?_
    have hQ := (hs.tripAt_height hg hN ((ι - 2) / 2)).2.2
    calc (G.delta b W x k ℓ N P : ℝ) * height (G.tripAt b W k ℓ N ((ι - 2) / 2)).2.2
        ≤ (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4)) * (2 * (2 : ℝ) ^ (η * n / 4)) := by
          gcongr
      _ = (2 : ℝ) ^ (B * n + 2 * P * (1 + η * n / 4) + 1 + η * n / 4) := by
          simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
      _ ≤ _ := by
          apply hmono
          unfold coordExp
          have : 0 ≤ hlog h * c0 * k := by positivity
          have : 0 ≤ 2 * (B + B₁) * k := by positivity
          have : 0 ≤ 2 * hlog h * (L + β) * k := by positivity
          nlinarith

omit [DecidableEq E] in
/-- (S2) for the multipliers: `H(m(t_j)) ≤ 2^{log₂ h · c_j k}` when `t_j ≤ c_j k`. -/
theorem height_invSlope_take (hg : GlobalOK G wv b S lam cg Cg h) {t : ℕ} {c : ℝ}
    (ht : (t : ℝ) ≤ c * k) :
    (height (G.invSlope (W.take t)) : ℝ) ≤ (2 : ℝ) ^ (hlog h * c * k) := by
  have ha : ∀ e, height (G.slope e) ≤ h := fun e => by
    have := hg.hh e; have := one_le_height (b e); nlinarith
  have h1 := le_trans (height_invSlope_le ha (W.take t))
    (Nat.pow_le_pow_right hg.one_le_h (List.length_take_le t W))
  have h2 : (height (G.invSlope (W.take t)) : ℝ) ≤ (h : ℝ) ^ t := by exact_mod_cast h1
  rw [pow_eq_two_rpow hg.one_le_h] at h2
  refine le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (hlog_nonneg hg.one_le_h)

/-- (S4) at one scale: `(c / D^{β'}) j k - C ≤ ∑_p λ_p v_p(m(t_j))` while the earlier groups
start before `T - k`. -/
theorem ScaleOK.S4_at (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hD : 1 ≤ D) {j : ℕ}
    (hj : ∀ j' < j, gt W k ℓ j' < W.length - k) :
    cg / (D : ℝ) ^ β' * j * k - Cg ≤
      ∑ p ∈ S, lam p * ((padicValRat p (G.invSlope (W.take (gt W k ℓ j))) : ℤ) : ℝ) := by
  have hl := hg.lin (W.take (gt W k ℓ j)) (hs.isWalk.take _) fun e he =>
    hs.inComp e (List.mem_of_mem_take he)
  have hlen : (W.take (gt W k ℓ j)).length = gt W k ℓ j := by
    simp only [List.length_take]
    have := gt_marked (w := W) (k := k) (ℓ := ℓ) j
    have := this.1; omega
  rw [hlen] at hl
  have hmg := hs.mul_le_gt j hj
  have hDp : (0 : ℝ) < (D : ℝ) ^ β' := by positivity
  have hmg' : (j : ℝ) * k ≤ gt W k ℓ j * (D : ℝ) ^ β' := by exact_mod_cast hmg
  have : cg / (D : ℝ) ^ β' * j * k ≤ cg * gt W k ℓ j := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hDp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hg.cg_pos.le
  exact le_trans (by linarith) hl

/-- (S5) at one scale: `v_p(δ x_t) ≥ -2Bk` for `p ∈ S` and `t ≤ T`. -/
theorem ScaleOK.S5_at (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (N P : ℕ) {t : ℕ} (ht : t ≤ W.length)
    {p : ℕ} (hp : p ∈ S) :
    -(2 * B) * (k : ℝ) ≤
      ((padicValRat p ((G.delta b W x k ℓ N P : ℚ) * x t) : ℤ) : ℝ) := by
  have hpp := hg.primes p hp
  have : Fact p.Prime := ⟨hpp⟩
  have hx0 := hs.x_ne_zero ht
  have hd0 : ((G.delta b W x k ℓ N P : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (delta_pos (G := G) (b := b) (W := W) (x := x) (k := k) (ℓ := ℓ) N P).ne'
  rw [padicValRat.mul hd0 hx0, padicValRat.of_nat]
  have h1 := neg_le_padicValRat_of_den_le hpp hx0 (hs.R2 t ht).2
  have hnk : (n : ℝ) ≤ 2 * k := by exact_mod_cast hs.n_le
  rw [Int.cast_add, Int.cast_natCast]
  have : (0 : ℝ) ≤ (padicValNat p (G.delta b W x k ℓ N P) : ℝ) := by positivity
  have : B * n ≤ 2 * B * k := by nlinarith
  linarith

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
