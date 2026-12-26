/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyCoords
public import CycleProductsFactorComplexityAffineWalks.SystemDef
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Assembling the system (Proposition 8.2, third part)

We build a system (`system_of_scales`) from global data `GlobalOK` and scales
`i ↦ (W_i, x_i, n_i, k_i, ℓ_i)` that satisfy `ScaleOK` with common constants, `k_i → ∞` and
`T_i / k_i → ∞`. The constants satisfy `B, B₁ ≥ 0`, `0 < η ≤ 1` and `D ≥ 1`, the weights have a
positive sum, and some `κ ≥ 0` bounds every `|b_e / a_e|`. The number `N_i` of groups is the largest
`N ≤ i` with `c_N k_i + k_i < T_i`, or `0` if there is none (`numGroups`); there are `𝗆 = 2P`
coordinates besides `Y_0`, with `φ_j = 2τ(j) + 1` and `ψ_j = 2τ(j) + 2`; the remainders are
`ξ_N = δ x_{t_N}`.

Departures from the written text: the system has `η/2` in place of `η` (the estimate
(Lemma 7.2) gives `|M_j Y_{φ_j}| ≤ 2^{-(η/2) k} |Y_0|` for all large `i` directly, which is
(S3) with any `ε > 0`); `c = c_g / D^{β'}`, `B_s = 2B`, and `C_0`, `C'_j` are explicit.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset Filter

/-- The eventual smallness used for (S3): for `a > 0`, eventually `C k 2^{-ak} ≤ 1/16` and
`2^{-ak} ≤ 1/16`. -/
theorem eventually_small {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * k * (2 : ℝ) ^ (-(a * k)) ≤ 1 / 16 ∧
      (2 : ℝ) ^ (-(a * k)) ≤ 1 / 16 := by
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-a) := by positivity
  have hr1 : (2 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have e : ∀ k : ℕ, (2 : ℝ) ^ (-(a * k)) = ((2 : ℝ) ^ (-a)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have h1 : Tendsto (fun k : ℕ => C * ((k : ℝ) * ((2 : ℝ) ^ (-a)) ^ k)) atTop (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul C
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  filter_upwards [(tendsto_order.1 h1).2 (1 / 16) (by norm_num),
    (tendsto_order.1 h2).2 (1 / 16) (by norm_num)] with k hk1 hk2
  rw [e, mul_assoc]
  exact ⟨hk1.le, hk2.le⟩

namespace SlopeGraph

variable {V : Type u} {E : Type v} [DecidableEq E] {G : SlopeGraph.{u, v} V E} {b : E → ℚ}
  {wv : V} {B B₁ η : ℝ} {h β β' L D : ℕ} {W : List E}
  {x : ℕ → ℚ} {n k ℓ : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

open FG

/-- Lemma 7.2 at one scale: if the boundary times `t_0` and `t_{j+1}` are at most `c k` and
`c κ k 2^{-ηk/4} ≤ 1/16`, `2^{-ηk/4} ≤ 1/16`, then `|m(t_j) δ R_j|` and
`|m(t_{j+1}) δ Q^out_j|` are at most `2^{-(η/2) k} |Y_0|`. -/
theorem ScaleOK.S3_at (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ e, |((b e / G.slope e : ℚ) : ℝ)| ≤ κ) {j : ℕ} (hj : gt W k ℓ j < W.length - k)
    {c : ℝ} (h0c : (gt W k ℓ 0 : ℝ) ≤ c * k) (h1c : (gt W k ℓ (j + 1) : ℝ) ≤ c * k)
    (hX1 : c * κ * k * (2 : ℝ) ^ (-(η / 4 * k)) ≤ 1 / 16)
    (hX2 : (2 : ℝ) ^ (-(η / 4 * k)) ≤ 1 / 16) (d : ℕ) :
    |((G.invSlope (W.take (gt W k ℓ j)) *
        ((d : ℚ) * (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).1) : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ (-(η / 2) * k) *
        |(((d : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℚ) : ℝ)| ∧
    |((G.invSlope (W.take (gt W k ℓ (j + 1))) *
        ((d : ℚ) * (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).2.2) : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ (-(η / 2) * k) *
        |(((d : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℚ) : ℝ)| := by
  have hη : 0 < η := by
    have := hs.large
    by_contra hcon; push Not at hcon
    have : η * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hs.one_le_k
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hs.k_le_n
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) * k ≤ c * k := by rw [zero_mul]; exact le_trans (by positivity) h0c
    exact le_of_mul_le_mul_right this hk0
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-(η / 4 * k)) := ⟨_, rfl⟩
  rw [← hqdef] at hX1 hX2
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hε : (2 : ℝ) ^ (-(η * n)) ≤ q ^ 4 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; nlinarith
  have hε' : (2 : ℝ) ^ (η * n / 4) * (2 : ℝ) ^ (-(η * n)) ≤ q ^ 3 := by
    rw [← Real.rpow_add (by norm_num), hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; nlinarith
  have hq2 : (2 : ℝ) ^ (-(η / 2) * k) = q ^ 2 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
  have hq3 : q ^ 3 ≤ q ^ 2 / 16 := by
    have : q ^ 3 = q * q ^ 2 := by ring
    rw [this]; nlinarith [pow_pos hq0 2]
  have hq2le : q ^ 2 ≤ 1 := by nlinarith
  have hε0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(η * n)) := by positivity
  have hlin : ∀ t : ℝ, 0 ≤ t → t ≤ c * k → t * κ * (2 : ℝ) ^ (-(η * n)) ≤ q ^ 3 / 16 := by
    intro t ht0 htc
    have h1 : t * κ ≤ c * κ * k := by nlinarith
    calc t * κ * (2 : ℝ) ^ (-(η * n)) ≤ c * κ * k * q ^ 4 :=
          mul_le_mul h1 hε hε0 (by positivity)
      _ = (c * κ * k * q) * q ^ 3 := by ring
      _ ≤ 1 / 16 * q ^ 3 := mul_le_mul_of_nonneg_right hX1 (by positivity)
      _ = q ^ 3 / 16 := by ring
  set X := |((x 0 : ℚ) : ℝ)| with hXdef
  have hX0 : 0 ≤ X := abs_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- `|Y_0| ≥ δ |x_0| / 2`
  have hgt0T : gt W k ℓ 0 ≤ W.length := le_trans (gt_marked 0).1 (Nat.sub_le _ _)
  have hl0 := hlin _ (Nat.cast_nonneg _) h0c
  have hb0 := (hs.branchConst_take_le hκ (gt W k ℓ 0) hgt0T (by nlinarith)).1
  have hY0 : (d : ℝ) * X / 2 ≤
      |(((d : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℚ) : ℝ)| := by
    rw [show (((d : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℚ) : ℝ) =
      (d : ℝ) * (((x 0 : ℚ) : ℝ) - ((G.branchConst b (W.take (gt W k ℓ 0)) : ℚ) : ℝ)) by
        push_cast; ring, abs_mul, Nat.abs_cast]
    have h1 := abs_sub_abs_le_abs_sub ((x 0 : ℚ) : ℝ)
      ((G.branchConst b (W.take (gt W k ℓ 0)) : ℚ) : ℝ)
    have h2 : (gt W k ℓ 0 : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * X ≤ q ^ 3 / 16 * X :=
      mul_le_mul_of_nonneg_right hl0 hX0
    have h3 : q ^ 3 / 16 * X ≤ X / 16 := by
      have : q ^ 3 ≤ 1 := by nlinarith
      nlinarith
    have h4 : X / 2 ≤ |((x 0 : ℚ) : ℝ) - ((G.branchConst b (W.take (gt W k ℓ 0)) : ℚ) : ℝ)| := by
      rw [← hXdef] at h1; nlinarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h4 hd0
  have hfin : ∀ a r : ℚ, |((a * r : ℚ) : ℝ)| ≤ q ^ 2 * X / 2 →
      |((a * ((d : ℚ) * r) : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (-(η / 2) * k) *
        |(((d : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) : ℚ) : ℝ)| := by
    intro a r har
    rw [show ((a * ((d : ℚ) * r) : ℚ) : ℝ) = (d : ℝ) * ((a * r : ℚ) : ℝ) by push_cast; ring,
      abs_mul, Nat.abs_cast, hq2]
    calc (d : ℝ) * |((a * r : ℚ) : ℝ)| ≤ d * (q ^ 2 * X / 2) := mul_le_mul_of_nonneg_left har hd0
      _ = q ^ 2 * (d * X / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hY0 (by positivity)
  have e1 : gt W k ℓ (j + 1) = runEnd W k ℓ (nxt W k (gt W k ℓ j)) := rfl
  have hl1 := hlin _ (Nat.cast_nonneg _) h1c
  have hsm : 2 * (runEnd W k ℓ (nxt W k (gt W k ℓ j)) : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1 := by
    rw [← e1]; nlinarith
  have hR := hs.size_R hg hκ hj hsm
  have hQ := hs.size_Qout hg hκ hj hsm
  rw [← e1] at hR hQ
  have hqX : 0 ≤ q ^ 2 * X := by positivity
  refine ⟨hfin _ _ (le_trans hR ?_), hfin _ _ (le_trans hQ ?_)⟩
  · have e : (4 * (gt W k ℓ (j + 1) : ℝ) * κ + 4 * (2 : ℝ) ^ (η * n / 4)) *
        (2 : ℝ) ^ (-(η * n)) * X = 4 * (((gt W k ℓ (j + 1) : ℝ) * κ * (2 : ℝ) ^ (-(η * n))) * X)
          + 4 * (((2 : ℝ) ^ (η * n / 4) * (2 : ℝ) ^ (-(η * n))) * X) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hl1 hX0
    have := mul_le_mul_of_nonneg_right hε' hX0
    have : q ^ 3 * X ≤ q ^ 2 / 16 * X := mul_le_mul_of_nonneg_right hq3 hX0
    linarith
  · have e : 4 * (2 : ℝ) ^ (η * n / 4) * (2 : ℝ) ^ (-(η * n)) * X =
        4 * (((2 : ℝ) ^ (η * n / 4) * (2 : ℝ) ^ (-(η * n))) * X) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hε' hX0
    have : q ^ 3 * X ≤ q ^ 2 / 16 * X := mul_le_mul_of_nonneg_right hq3 hX0
    linarith

/-- The number of groups `N_i` used at a scale (Proposition 8.2): the largest `N ≤ i` with
`c_N k + k < T`, or `0` if there is none. -/
noncomputable def numGroups (c : ℕ → ℝ) (T k i : ℕ) : ℕ :=
  Nat.findGreatest (fun N => c N * (k : ℝ) + k < T) i

/-- Up to `N_i` groups, the boundary times start before `T - k` and satisfy `t_j ≤ c_j k`. -/
theorem ScaleOK.numGroups_good (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (i : ℕ) :
    (∀ j < numGroups (bnd (runA1 cg (∑ p ∈ S, lam p) h) (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h)
        cg L) W.length k i, gt W k ℓ j < W.length - k) ∧
      ∀ j ≤ numGroups (bnd (runA1 cg (∑ p ∈ S, lam p) h)
        (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L) W.length k i,
        (gt W k ℓ j : ℝ) ≤ bnd (runA1 cg (∑ p ∈ S, lam p) h)
          (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L j * k := by
  have hΛ : 0 ≤ ∑ p ∈ S, lam p := sum_nonneg hg.lam_nonneg
  have hh0 := hlog_nonneg hg.one_le_h
  have ha1 : cg ≤ runA1 cg (∑ p ∈ S, lam p) h := by
    unfold runA1; have : 0 ≤ 2 * (∑ p ∈ S, lam p) * hlog h := by positivity
    linarith
  have ha2 : 0 ≤ runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h := by
    unfold runA2
    have : 0 ≤ (∑ p ∈ S, lam p) * (4 * B + 2 * B₁ + 4 * hlog h) := by positivity
    have : 0 ≤ max Cg 0 := le_max_right _ _
    have := hg.cg_pos
    linarith
  have hmono := bnd_mono (L := L) ha1 ha2 hg.cg_pos
  have hk0 : (0 : ℝ) ≤ k := by positivity
  rcases Nat.eq_zero_or_pos (numGroups (bnd (runA1 cg (∑ p ∈ S, lam p) h)
      (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L) W.length k i) with h0 | hpos
  · rw [h0]
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hs.gt_le_bnd hg hB hB₁ 0 fun j' hj' => absurd hj' (Nat.not_lt_zero _)
  · have hP : bnd (runA1 cg (∑ p ∈ S, lam p) h) (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L
        (numGroups (bnd (runA1 cg (∑ p ∈ S, lam p) h) (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h)
          cg L) W.length k i) * (k : ℝ) + k < W.length :=
      Nat.findGreatest_of_ne_zero (P := fun N => bnd (runA1 cg (∑ p ∈ S, lam p) h)
        (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L N * (k : ℝ) + k < W.length) rfl hpos.ne'
    have hall : ∀ j ≤ numGroups (bnd (runA1 cg (∑ p ∈ S, lam p) h)
        (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L) W.length k i,
        bnd (runA1 cg (∑ p ∈ S, lam p) h) (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L j * k + k <
          W.length := fun j hj =>
      lt_of_le_of_lt (by have := mul_le_mul_of_nonneg_right (hmono hj) hk0; linarith) hP
    have := hs.gt_good hg hB hB₁ hall
    exact ⟨fun j hj => (this j hj.le).2, fun j hj => (this j hj).1⟩

/-- The coordinate `Y_0`. -/
theorem coord_zero (N P : ℕ) : G.coord b W x k ℓ N P 0 =
    (G.delta b W x k ℓ N P : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) := by
  unfold coord
  split_ifs <;> first | rfl | omega

/-- The coordinate `Y_{2τ+1} = δ R_τ`. -/
theorem coord_odd (N P τ : ℕ) : G.coord b W x k ℓ N P (2 * τ + 1) =
    (G.delta b W x k ℓ N P : ℚ) * (G.tripAt b W k ℓ N τ).1 := by
  simp only [coord, show 2 * τ + 1 ≠ 0 by omega, show (2 * τ + 1) % 2 = 1 by omega,
    show (2 * τ + 1 - 1) / 2 = τ by omega, ↓reduceIte]

/-- The coordinate `Y_{2τ+2} = δ Q^out_τ`. -/
theorem coord_even (N P τ : ℕ) : G.coord b W x k ℓ N P (2 * τ + 2) =
    (G.delta b W x k ℓ N P : ℚ) * (G.tripAt b W k ℓ N τ).2.2 := by
  simp only [coord, show 2 * τ + 2 ≠ 0 by omega, show (2 * τ + 2) % 2 ≠ 1 by omega,
    show (2 * τ + 2 - 2) / 2 = τ by omega, ↓reduceIte]

/-- The coordinates at `φ_j` and `ψ_j` are `δ R_j` and `δ Q^out_j` for groups `j < N`. -/
theorem ScaleOK.coord_phi_psi (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {N : ℕ}
    (hN : ∀ j < N, gt W k ℓ j < W.length - k) {j : ℕ} (hj : j < N) :
    G.coord b W x k ℓ N ((β' + 1) ^ (β + 1) * β)
        ((2 * G.tauOf b W k ℓ N j + 1) % (2 * ((β' + 1) ^ (β + 1) * β) + 1)) =
      (G.delta b W x k ℓ N ((β' + 1) ^ (β + 1) * β) : ℚ) *
        (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).1 ∧
    G.coord b W x k ℓ N ((β' + 1) ^ (β + 1) * β)
        ((2 * G.tauOf b W k ℓ N j + 2) % (2 * ((β' + 1) ^ (β + 1) * β) + 1)) =
      (G.delta b W x k ℓ N ((β' + 1) ^ (β + 1) * β) : ℚ) *
        (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).2.2 := by
  obtain ⟨hlt, he⟩ := tripAt_tauOf (G := G) (b := b) (W := W) (k := k) (ℓ := ℓ) hj
  have hP := hs.length_tripList (G := G) (b := b) hN
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), coord_odd, coord_even, he]
  exact ⟨rfl, rfl⟩

end SlopeGraph

open SlopeGraph FG

/-- Proposition 8.2, assembly: scales `i ↦ (W_i, x_i, n_i, k_i, ℓ_i)` with common constants,
`k_i → ∞` and `T_i / k_i → ∞` (in the form `C k_i + k_i < T_i` eventually, for every `C`) give
a system over `S`. -/
theorem system_of_scales {V : Type u} {E : Type v} [DecidableEq E] {G : SlopeGraph.{u, v} V E}
    {wv : V} {b : E → ℚ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg B B₁ η κ : ℝ} {h β β' L D : ℕ}
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hη : 0 < η)
    (hη1 : η ≤ 1) (hD : 1 ≤ D) (hΛ : 0 < ∑ p ∈ S, lam p) (hκ0 : 0 ≤ κ)
    (hκ : ∀ e, |((b e / G.slope e : ℚ) : ℝ)| ≤ κ)
    (Wf : ℕ → List E) (xf : ℕ → ℕ → ℚ) (nf kf ℓf : ℕ → ℕ)
    (hs : ∀ i, ScaleOK G wv b B B₁ η h β β' L D (Wf i) (xf i) (nf i) (kf i) (ℓf i))
    (hk : Tendsto kf atTop atTop)
    (hT : ∀ C : ℝ, ∀ᶠ i in atTop, C * kf i + kf i < (Wf i).length) :
    Nonempty (System S) := by
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℝ, cf = bnd (runA1 cg (∑ p ∈ S, lam p) h)
      (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L := ⟨_, rfl⟩
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ → ℕ, Nf = fun i => numGroups cf (Wf i).length (kf i) i :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = (β' + 1) ^ (β + 1) * β := ⟨_, rfl⟩
  have hgood : ∀ i, (∀ j < Nf i, gt (Wf i) (kf i) (ℓf i) j < (Wf i).length - kf i) ∧
      ∀ j ≤ Nf i, (gt (Wf i) (kf i) (ℓf i) j : ℝ) ≤ cf j * kf i := by
    intro i; rw [hNf, hcf]; exact (hs i).numGroups_good hg hB hB₁ i
  have hΛ0 : 0 ≤ ∑ p ∈ S, lam p := hΛ.le
  have hh0 := hlog_nonneg hg.one_le_h
  have ha1 : cg ≤ runA1 cg (∑ p ∈ S, lam p) h := by
    unfold runA1; have : 0 ≤ 2 * (∑ p ∈ S, lam p) * hlog h := by positivity
    linarith
  have ha2 : 0 ≤ runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h := by
    unfold runA2
    have : 0 ≤ (∑ p ∈ S, lam p) * (4 * B + 2 * B₁ + 4 * hlog h) := by positivity
    have : 0 ≤ max Cg 0 := le_max_right _ _
    have := hg.cg_pos
    linarith
  have hmono : Monotone cf := hcf ▸ bnd_mono (L := L) ha1 ha2 hg.cg_pos
  have hNt : Tendsto Nf atTop atTop := tendsto_atTop.2 fun M => by
    filter_upwards [hT (cf M), eventually_ge_atTop M] with i h1 h2
    rw [hNf]
    exact Nat.le_findGreatest h2 h1
  have hpp : ∀ i j, j < Nf i →
      G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
          ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 1) % (2 * P + 1)) =
        (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) *
          (G.tripleOf b (shape (Wf i) (kf i) (ℓf i) (gt (Wf i) (kf i) (ℓf i) j))).1 ∧
      G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
          ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 2) % (2 * P + 1)) =
        (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) *
          (G.tripleOf b (shape (Wf i) (kf i) (ℓf i) (gt (Wf i) (kf i) (ℓf i) j))).2.2 := by
    intro i j hj; rw [hPdef]; exact (hs i).coord_phi_psi (hgood i).1 hj
  have hc0 : ∀ i, (gt (Wf i) (kf i) (ℓf i) 0 : ℝ) ≤ cf 0 * kf i :=
    fun i => (hgood i).2 0 (Nat.zero_le _)
  have hgtT : ∀ i j, gt (Wf i) (kf i) (ℓf i) j ≤ (Wf i).length :=
    fun i j => le_trans (gt_marked j).1 (Nat.sub_le _ _)
  refine ⟨{
    k := kf
    one_le_k := fun i => (hs i).one_le_k
    tendsto_k := hk
    m := 2 * P
    Y := fun i ι => G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P ι.val
    Y_sint := fun i ι => coord_sint hg _ P (Nat.lt_succ_iff.1 ι.isLt)
    Y_zero_ne := ?_
    N := Nf
    tendsto_N := hNt
    M := fun i j => G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) j))
    M_sunit := fun i j _ => isSUnit_invSlope hg.slope_unit _
    φ := fun i j => ⟨(2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 1) % (2 * P + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩
    ψ := fun i j => ⟨(2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 2) % (2 * P + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩
    ξ := fun i n => (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) *
      xf i (gt (Wf i) (kf i) (ℓf i) n)
    C₀ := coordExp B B₁ (cf 0) h β L P
    C' := fun j => hlog h * cf j
    η := η / 2
    c := cg / (D : ℝ) ^ β'
    Cs := Cg
    Bs := 2 * B
    lam := lam
    η_pos := by positivity
    c_pos := div_pos hg.cg_pos (by positivity)
    lam_nonneg := hg.lam_nonneg
    lam_sum_pos := hΛ
    S1 := ?_
    S2Y := fun i ι => (hs i).coord_height hg hB hB₁ hη1 (hgood i).1 (hc0 i) P
    S2M := fun i j hj => height_invSlope_take hg ((hgood i).2 j hj)
    S3 := ?_
    S4 := fun i j hj => (hs i).S4_at hg hD fun j' hj' => (hgood i).1 j' (by omega)
    S5 := fun i n _ _ p hp => (hs i).S5_at hg hB _ P (hgtT i n) hp }⟩
  · -- `Y_0 ≠ 0`
    intro i
    have h1 := (hs i).S1_at hg (hgood i).1
      (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) 0 (Nat.zero_le _)
    simp only [range_zero, sum_empty, sub_zero, add_zero] at h1
    show G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P 0 ≠ 0
    rw [coord_zero, h1]
    refine mul_ne_zero (invSlope_pos _).ne' (mul_ne_zero ?_ ((hs i).x_ne_zero (hgtT i 0)))
    exact_mod_cast (delta_pos (G := G) (b := b) (W := Wf i) (x := xf i) (k := kf i)
      (ℓ := ℓf i) (Nf i) P).ne'
  · -- (S1)
    intro i n hn
    have h1 := (hs i).S1_at hg (hgood i).1
      (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) n hn
    show G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P 0 -
        ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) j)) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 1) % (2 * P + 1)) +
        ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) (j + 1))) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 2) % (2 * P + 1)) = _
    have e1 : ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) j)) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 1) % (2 * P + 1)) =
        ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) j)) *
          ((G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) *
            (G.tripleOf b (shape (Wf i) (kf i) (ℓf i) (gt (Wf i) (kf i) (ℓf i) j))).1) :=
      sum_congr rfl fun j hj => by rw [(hpp i j (lt_of_lt_of_le (mem_range.1 hj) hn)).1]
    have e2 : ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) (j + 1))) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 2) % (2 * P + 1)) =
        ∑ j ∈ range n, G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) (j + 1))) *
          ((G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P : ℚ) *
            (G.tripleOf b (shape (Wf i) (kf i) (ℓf i) (gt (Wf i) (kf i) (ℓf i) j))).2.2) :=
      sum_congr rfl fun j hj => by rw [(hpp i j (lt_of_lt_of_le (mem_range.1 hj) hn)).2]
    rw [coord_zero, e1, e2]
    exact h1
  · -- (S3)
    intro j ε hε
    filter_upwards [hNt.eventually_ge_atTop (j + 1),
      hk.eventually (eventually_small (a := η / 4) (by positivity) (cf (j + 1) * κ))]
      with i hi hsmi
    obtain ⟨g1, g2⟩ := hgood i
    have hj : gt (Wf i) (kf i) (ℓf i) j < (Wf i).length - kf i := g1 j (by omega)
    have h0c : (gt (Wf i) (kf i) (ℓf i) 0 : ℝ) ≤ cf (j + 1) * kf i :=
      le_trans (hc0 i) (mul_le_mul_of_nonneg_right (hmono (Nat.zero_le _)) (by positivity))
    obtain ⟨r1, r2⟩ := (hs i).S3_at hg hκ0 hκ hj h0c (g2 (j + 1) hi) hsmi.1 hsmi.2
      (G.delta b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P)
    have hk0 : (0 : ℝ) ≤ kf i := by positivity
    have hm : (2 : ℝ) ^ (-(η / 2) * kf i) ≤ (2 : ℝ) ^ ((-(η / 2) + ε) * kf i) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hpp' := hpp i j (by omega)
    show |((G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) j)) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 1) % (2 * P + 1)) : ℚ) : ℝ)| ≤
        (2 : ℝ) ^ ((-(η / 2) + ε) * kf i) *
          |((G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P 0 : ℚ) : ℝ)| ∧
      |((G.invSlope ((Wf i).take (gt (Wf i) (kf i) (ℓf i) (j + 1))) *
          G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P
            ((2 * G.tauOf b (Wf i) (kf i) (ℓf i) (Nf i) j + 2) % (2 * P + 1)) : ℚ) : ℝ)| ≤
        (2 : ℝ) ^ ((-(η / 2) + ε) * kf i) *
          |((G.coord b (Wf i) (xf i) (kf i) (ℓf i) (Nf i) P 0 : ℚ) : ℝ)|
    rw [hpp'.1, hpp'.2, coord_zero]
    exact ⟨le_trans r1 (mul_le_mul_of_nonneg_right hm (abs_nonneg _)),
      le_trans r2 (mul_le_mul_of_nonneg_right hm (abs_nonneg _))⟩

end CycleProductsFactorComplexityAffineWalks
