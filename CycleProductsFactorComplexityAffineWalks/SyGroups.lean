/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyBoundary

/-!
# Groups and real sizes (Section 6.5 and Section 7)

The triple `(R_j, Q^in_j, Q^out_j)` of a group is the function `tripleOf` of its shape
(`FG.shape`): `(g(U) + M(U) Q(Z), Q(Z), Q(Z°))` in case (2) and `(g(U), 0, 0)` in case (1).

* Lemma 6.5(a): `ScaleOK.group_identity`, `x_t = R + M(w[t, t')) (x_{t'} - Q^out)` for the
  group from `t` to `t' = ρ_q(nxt t)`;
* Lemma 6.5(b): `shape_length` (`|U| ≤ Lk + βℓ`, `|Z|, |Z°| ≤ βℓ`) and the height bounds
  `ScaleOK.height_triple_*`;
* integrality of `δ R`, `δ Q` once `δ` is a multiple of the denominators of the anchors;
* Section 7: `ScaleOK.branchConst_take_le` replaces Lemma 7.1(a) by a discrete Grönwall
  argument (`|g(w[0, s))| ≤ 2 s κ 2^{-ηn} |x_0|` and `m(s) ≤ 2 |x_0| 2^{-ηn}` while
  `2 s κ 2^{-ηn} ≤ 1`), and `ScaleOK.size_R`, `ScaleOK.size_Qout` replace Lemma 7.2(b), (c) by
  explicit bounds. Under the smallness hypotheses of `ScaleOK.S3_at` they yield the gap `η/2`
  there, in place of `η`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (b : E → ℚ)

/-- The triple `(R, Q^in, Q^out)` of a group with shape `(case, U, Z, Z°)` (Section 6.5). -/
def tripleOf (sh : Bool × List E × List E × List E) : ℚ × ℚ × ℚ :=
  if sh.1 then
    (G.branchConst b sh.2.1 + G.invSlope sh.2.1 * G.anchor b sh.2.2.1, G.anchor b sh.2.2.1,
      G.anchor b sh.2.2.2)
  else (G.branchConst b sh.2.1, 0, 0)

variable [DecidableEq E] {G b} {wv : V} {B B₁ η : ℝ} {h β β' L D : ℕ} {W : List E}
  {x : ℕ → ℚ} {n k ℓ : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

open FG

/-- Lemma 6.5(a): for a group from `t < T - k` to `t' = ρ_q(nxt t)`,
`x_t = R + M(w[t, t')) (x_{t'} - Q^out)`. -/
theorem ScaleOK.group_identity (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {t : ℕ} (ht : t < W.length - k) :
    x t = (G.tripleOf b (shape W k ℓ t)).1 +
      G.invSlope ((W.drop t).take (runEnd W k ℓ (nxt W k t) - t)) *
        (x (runEnd W k ℓ (nxt W k t)) - (G.tripleOf b (shape W k ℓ t)).2.2) := by
  have hm : IsMarked W k (nxt W k t) := (nxt_spec ht).2.1
  have htn : t ≤ nxt W k t := le_nxt t
  have hre : runEnd W k ℓ (nxt W k t) ≤ W.length - k := runEnd_le hm.1
  have hre2 : nxt W k t ≤ runEnd W k ℓ (nxt W k t) := rho_mono _ (Nat.zero_le _)
  unfold tripleOf shape
  by_cases hrep : Rep W k ℓ (nxt W k t)
  · simp only [hrep, ↓reduceIte]
    obtain ⟨-, -, -, htπ, -, -⟩ := hs.run_periodic hm hrep
    obtain ⟨-, hid⟩ := hs.run_identity hg hm hrep
    set rs := runStart W k ℓ (nxt W k t)
    set re := runEnd W k ℓ (nxt W k t)
    have hrs : nxt W k t ≤ rs := by
      have := rho_mono (w := W) (k := k) (nxt W k t) (Nat.zero_le (runY1 W k ℓ (nxt W k t)))
      simpa [rs, runStart] using this
    have hx := hs.states.eq_branch (rs - t) t (by omega)
    rw [show t + (rs - t) = rs by omega, hid] at hx
    have hsplit :
        (W.drop t).take (re - t) = (W.drop t).take (rs - t) ++ (W.drop rs).take (re - rs) := by
      rw [show re - t = (rs - t) + (re - rs) by omega, List.take_add, List.drop_drop,
        show t + (rs - t) = rs by omega]
    rw [hx, hsplit, invSlope_append, branch]
    ring
  · simp only [hrep, Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hx := hs.states.eq_branch (runEnd W k ℓ (nxt W k t) - t) t (by omega)
    rw [show t + (runEnd W k ℓ (nxt W k t) - t) = runEnd W k ℓ (nxt W k t) by omega] at hx
    rw [hx, branch]

/-- Lemma 6.5(b), lengths: `|U| ≤ Lk + βℓ` and `|Z|, |Z°| ≤ βℓ` for a group from `t < T - k`. -/
theorem ScaleOK.shape_length (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {t : ℕ}
    (ht : t < W.length - k) :
    (shape W k ℓ t).2.1.length ≤ L * k + β * ℓ ∧ (shape W k ℓ t).2.2.1.length ≤ β * ℓ ∧
      (shape W k ℓ t).2.2.2.length ≤ β * ℓ := by
  have hm : IsMarked W k (nxt W k t) := (nxt_spec ht).2.1
  have hnx : nxt W k t - t ≤ L * k := le_trans (nxt_sub_le hs.one_le_k hs.k_lt.le ht) hs.facs_le
  have htn : t ≤ nxt W k t := le_nxt t
  have hβ1 : (β - 1) * ℓ ≤ β * ℓ := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold shape
  by_cases hrep : Rep W k ℓ (nxt W k t)
  · simp only [hrep, ↓reduceIte, List.length_take, List.length_drop]
    obtain ⟨-, hπβ, hst, -, -, -⟩ := hs.run_periodic hm hrep
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · simp only [hrep, ↓reduceIte, List.length_take, List.length_drop, List.length_nil,
      Nat.zero_le, and_true]
    have := runEnd_le_of_noRep hm hs.k_lt.le hs.marks_le hrep
    omega

/-- Lemma 6.5(b), anchors: `H(Q^in), H(Q^out) ≤ 2^{1 + ηn/4}`. -/
theorem ScaleOK.height_triple_Q (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {t : ℕ} (ht : t < W.length - k) :
    (height (G.tripleOf b (shape W k ℓ t)).2.1 : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) ∧
      (height (G.tripleOf b (shape W k ℓ t)).2.2 : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) := by
  obtain ⟨-, h2, h3⟩ := hs.shape_length ht
  have h0 : (height (0 : ℚ) : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) := by
    rw [height_zero]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (η * n / 4) :=
      Real.one_le_rpow (by norm_num) (by have := hs.large; linarith)
    push_cast; linarith
  unfold tripleOf
  split_ifs
  · exact ⟨hs.height_anchor hg h2, hs.height_anchor hg h3⟩
  · exact ⟨h0, h0⟩

/-- Lemma 6.5(b), the first coordinate: `H(R) ≤ 4 h^{2(Lk + βℓ)} 2^{ηn/4}`. -/
theorem ScaleOK.height_triple_R (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {t : ℕ} (ht : t < W.length - k) :
    (height (G.tripleOf b (shape W k ℓ t)).1 : ℝ) ≤
      4 * (h : ℝ) ^ (2 * (L * k + β * ℓ)) * (2 : ℝ) ^ (η * n / 4) := by
  obtain ⟨h1, h2, -⟩ := hs.shape_length ht
  set U := (shape W k ℓ t).2.1
  have ha : ∀ e, height (G.slope e) ≤ h := fun e => by
    have := hg.hh e; have := one_le_height (b e); nlinarith
  have hgU : (height (G.branchConst b U) : ℝ) ≤ (h : ℝ) ^ (L * k + β * ℓ) := by
    have := le_trans (height_branchConst_le hg.hh U) (Nat.pow_le_pow_right hg.one_le_h h1)
    exact_mod_cast this
  have hMU : (height (G.invSlope U) : ℝ) ≤ (h : ℝ) ^ (L * k + β * ℓ) := by
    have := le_trans (height_invSlope_le ha U) (Nat.pow_le_pow_right hg.one_le_h h1)
    exact_mod_cast this
  have hh1 : (1 : ℝ) ≤ (h : ℝ) ^ (L * k + β * ℓ) :=
    one_le_pow₀ (by exact_mod_cast hg.one_le_h)
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ (η * n / 4) :=
    Real.one_le_rpow (by norm_num) (by have := hs.large; linarith)
  have hsq : (h : ℝ) ^ (2 * (L * k + β * ℓ)) =
      (h : ℝ) ^ (L * k + β * ℓ) * (h : ℝ) ^ (L * k + β * ℓ) := by rw [two_mul, pow_add]
  rw [hsq]
  unfold tripleOf
  split_ifs
  · have hQ := hs.height_anchor hg (Z := (shape W k ℓ t).2.2.1) h2
    have e1 : (height (G.branchConst b U + G.invSlope U * G.anchor b (shape W k ℓ t).2.2.1) : ℝ)
        ≤ 2 * height (G.branchConst b U) *
          (height (G.invSlope U) * height (G.anchor b (shape W k ℓ t).2.2.1)) := by
      have := height_add_le (G.branchConst b U) (G.invSlope U * G.anchor b (shape W k ℓ t).2.2.1)
      have h' := height_mul_le (G.invSlope U) (G.anchor b (shape W k ℓ t).2.2.1)
      have : height (G.branchConst b U + G.invSlope U * G.anchor b (shape W k ℓ t).2.2.1) ≤
          2 * height (G.branchConst b U) *
            (height (G.invSlope U) * height (G.anchor b (shape W k ℓ t).2.2.1)) :=
        le_trans this (Nat.mul_le_mul_left _ h')
      exact_mod_cast this
    refine le_trans e1 ?_
    have : (0 : ℝ) ≤ height (G.branchConst b U) := by positivity
    have : (0 : ℝ) ≤ height (G.invSlope U) := by positivity
    have : (0 : ℝ) ≤ height (G.anchor b (shape W k ℓ t).2.2.1) := by positivity
    calc 2 * (height (G.branchConst b U) : ℝ) *
          (height (G.invSlope U) * height (G.anchor b (shape W k ℓ t).2.2.1))
        ≤ 2 * (h : ℝ) ^ (L * k + β * ℓ) *
          ((h : ℝ) ^ (L * k + β * ℓ) * (2 * (2 : ℝ) ^ (η * n / 4))) := by gcongr
      _ = _ := by ring
  · have : (0 : ℝ) ≤ (h : ℝ) ^ (L * k + β * ℓ) := by positivity
    nlinarith

/-- A multiple `d q` of a rational by a multiple `d` of its denominator is an integer. -/
theorem exists_int_of_den_dvd {q : ℚ} {d : ℕ} (hd : q.den ∣ d) : ∃ z : ℤ, (d : ℚ) * q = z := by
  obtain ⟨c, rfl⟩ := hd
  refine ⟨c * q.num, ?_⟩
  push_cast
  rw [mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]

omit [DecidableEq E] in
/-- Integrality in Proposition 8.2: if `δ` is a multiple of the denominators of the anchors of
a triple, then `δ R` and `δ Q^out` lie in `ℤ_S`. -/
theorem isSInt_triple (hg : GlobalOK G wv b S lam cg Cg h) (sh : Bool × List E × List E × List E)
    {d : ℕ} (hd1 : (G.tripleOf b sh).2.1.den ∣ d) (hd2 : (G.tripleOf b sh).2.2.den ∣ d) :
    IsSInt S ((d : ℚ) * (G.tripleOf b sh).1) ∧ IsSInt S ((d : ℚ) * (G.tripleOf b sh).2.2) := by
  obtain ⟨z2, hz2⟩ := exists_int_of_den_dvd hd2
  refine ⟨?_, by rw [hz2]; exact isSInt_intCast z2⟩
  have hU := isSInt_branchConst hg.slope_unit hg.b_int sh.2.1
  have hdn : IsSInt S (d : ℚ) := isSInt_natCast d
  unfold tripleOf at hd1 ⊢
  split_ifs with hc
  · simp only [hc, ↓reduceIte] at hd1
    obtain ⟨z1, hz1⟩ := exists_int_of_den_dvd hd1
    rw [mul_add, show (d : ℚ) * (G.invSlope sh.2.1 * G.anchor b sh.2.2.1) =
      G.invSlope sh.2.1 * ((d : ℚ) * G.anchor b sh.2.2.1) by ring, hz1]
    exact (hdn.mul hU).add ((isSUnit_invSlope hg.slope_unit _).isSInt.mul (isSInt_intCast z1))
  · exact hdn.mul hU

/-! ### Section 7: real sizes -/

/-- Lemma 7.1, replaced by a discrete Grönwall argument: if `|b_e / a_e| ≤ κ` for every edge
and `2 s κ 2^{-ηn} ≤ 1`, then `|g(w[0, s))| ≤ 2 s κ 2^{-ηn} |x_0|` and
`m(s) = M(w[0, s)) ≤ 2 |x_0| 2^{-ηn}`. -/
theorem ScaleOK.branchConst_take_le (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    {κ : ℝ} (hκ : ∀ e, |((b e / G.slope e : ℚ) : ℝ)| ≤ κ) :
    ∀ s, s ≤ W.length → 2 * s * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1 →
      |((G.branchConst b (W.take s) : ℚ) : ℝ)| ≤
          2 * s * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| ∧
        ((G.invSlope (W.take s) : ℚ) : ℝ) ≤ 2 * |((x 0 : ℚ) : ℝ)| * (2 : ℝ) ^ (-(η * n)) := by
  have hε : (0 : ℝ) < (2 : ℝ) ^ (-(η * n)) := by positivity
  have hεx : ∀ s, s ≤ W.length → (2 : ℝ) ^ (-(η * n)) * |((x s : ℚ) : ℝ)| ≥ 1 := by
    intro s hsT
    have := (hs.R2 s hsT).1
    have e : (2 : ℝ) ^ (-(η * n)) * (2 : ℝ) ^ (η * n) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    nlinarith
  have hκ0 : 0 ≤ κ := by
    rcases W with _ | ⟨e, W⟩
    · have := hs.k_lt; simp at this
    · exact le_trans (abs_nonneg _) (hκ e)
  -- the multiplier bound from the gap bound
  have hm : ∀ s, s ≤ W.length →
      |((G.branchConst b (W.take s) : ℚ) : ℝ)| ≤ |((x 0 : ℚ) : ℝ)| →
      ((G.invSlope (W.take s) : ℚ) : ℝ) ≤ 2 * |((x 0 : ℚ) : ℝ)| * (2 : ℝ) ^ (-(η * n)) := by
    intro s hsT hG
    have hx := hs.states.eq_branch s 0 (by omega)
    simp only [List.drop_zero, Nat.zero_add, branch] at hx
    have hxr : ((x 0 : ℚ) : ℝ) = ((G.branchConst b (W.take s) : ℚ) : ℝ) +
        ((G.invSlope (W.take s) : ℚ) : ℝ) * ((x s : ℚ) : ℝ) := by exact_mod_cast hx
    have hM0 : (0 : ℝ) < ((G.invSlope (W.take s) : ℚ) : ℝ) := by
      exact_mod_cast G.invSlope_pos _
    have h1 : ((G.invSlope (W.take s) : ℚ) : ℝ) * |((x s : ℚ) : ℝ)| ≤ 2 * |((x 0 : ℚ) : ℝ)| := by
      have e1 : ((G.invSlope (W.take s) : ℚ) : ℝ) * ((x s : ℚ) : ℝ) =
          ((x 0 : ℚ) : ℝ) - ((G.branchConst b (W.take s) : ℚ) : ℝ) := by linarith
      have e2 : ((G.invSlope (W.take s) : ℚ) : ℝ) * |((x s : ℚ) : ℝ)| =
          |((G.invSlope (W.take s) : ℚ) : ℝ) * ((x s : ℚ) : ℝ)| := by
        rw [abs_mul, abs_of_pos hM0]
      rw [e2, e1]
      calc _ ≤ |((x 0 : ℚ) : ℝ)| + |((G.branchConst b (W.take s) : ℚ) : ℝ)| := abs_sub _ _
        _ ≤ _ := by linarith
    have h2 := hεx s hsT
    have : ((G.invSlope (W.take s) : ℚ) : ℝ) ≤
        ((G.invSlope (W.take s) : ℚ) : ℝ) * ((2 : ℝ) ^ (-(η * n)) * |((x s : ℚ) : ℝ)|) := by
      nlinarith
    nlinarith
  intro s
  induction s with
  | zero => intro _ _; simp only [List.take_zero, branchConst_nil, Rat.cast_zero, abs_zero,
      Nat.cast_zero, mul_zero, zero_mul, le_refl, true_and]
            exact hm 0 (Nat.zero_le _) (by simp)
  | succ s ih =>
    intro hsT hsmall
    have hsmall' : 2 * s * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1 := by
      have : 2 * (s : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 2 * ((s + 1 : ℕ) : ℝ) * κ *
          (2 : ℝ) ^ (-(η * n)) := by push_cast; nlinarith
      linarith
    obtain ⟨ih1, -⟩ := ih (by omega) hsmall'
    have hG : |((G.branchConst b (W.take s) : ℚ) : ℝ)| ≤ |((x 0 : ℚ) : ℝ)| := by
      have : 0 ≤ |((x 0 : ℚ) : ℝ)| := abs_nonneg _
      nlinarith
    have hms := hm s (by omega) hG
    have hst : W.take (s + 1) = W.take s ++ [W[s]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hgs : G.branchConst b (W.take (s + 1)) =
        G.branchConst b (W.take s) + G.invSlope (W.take s) * (-(b W[s] / G.slope W[s])) := by
      rw [hst, branchConst_append]
      simp only [branchConst_cons, branchConst_nil, zero_sub, neg_div]
    have hG1 : |((G.branchConst b (W.take (s + 1)) : ℚ) : ℝ)| ≤
        2 * ((s + 1 : ℕ) : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by
      rw [hgs]
      push_cast
      have hM0 : (0 : ℝ) ≤ ((G.invSlope (W.take s) : ℚ) : ℝ) := by
        exact_mod_cast (G.invSlope_pos _).le
      have hbk := hκ W[s]
      push_cast at hbk
      calc |((G.branchConst b (W.take s) : ℚ) : ℝ) +
            ((G.invSlope (W.take s) : ℚ) : ℝ) * -((b W[s] : ℝ) / (G.slope W[s] : ℝ))|
          ≤ |((G.branchConst b (W.take s) : ℚ) : ℝ)| +
            ((G.invSlope (W.take s) : ℚ) : ℝ) * |(b W[s] : ℝ) / (G.slope W[s] : ℝ)| := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_neg, abs_of_nonneg hM0]
        _ ≤ 2 * s * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| +
            (2 * |((x 0 : ℚ) : ℝ)| * (2 : ℝ) ^ (-(η * n))) * κ := by gcongr
        _ = 2 * ((s : ℝ) + 1) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by ring
    refine ⟨hG1, hm (s + 1) hsT ?_⟩
    have : 0 ≤ |((x 0 : ℚ) : ℝ)| := abs_nonneg _
    nlinarith

omit [DecidableEq E] in
/-- (6.2) for prefixes: `w[0, e) = w[0, t) w[t, e)`. -/
theorem take_eq_take_append {t e : ℕ} (hte : t ≤ e) :
    W.take e = W.take t ++ (W.drop t).take (e - t) := by
  rw [← List.take_add, Nat.add_sub_cancel' hte]

omit [DecidableEq E] in
/-- (6.2) for prefixes: `m(e) = m(t) M(w[t, e))`. -/
theorem invSlope_take_add {t e : ℕ} (hte : t ≤ e) :
    G.invSlope (W.take e) = G.invSlope (W.take t) * G.invSlope ((W.drop t).take (e - t)) := by
  rw [take_eq_take_append hte, invSlope_append]

omit [DecidableEq E] in
/-- (6.2) for prefixes: `g(w[0, e)) = g(w[0, t)) + m(t) g(w[t, e))`. -/
theorem branchConst_take_add {t e : ℕ} (hte : t ≤ e) :
    G.branchConst b (W.take e) = G.branchConst b (W.take t) +
      G.invSlope (W.take t) * G.branchConst b ((W.drop t).take (e - t)) := by
  rw [take_eq_take_append hte, branchConst_append]

/-- The word `U` of a group from `t` is `w[t, e)` for some `t ≤ e ≤ ρ_q(nxt t)`. -/
theorem shape_U (t : ℕ) : ∃ e, t ≤ e ∧ e ≤ runEnd W k ℓ (nxt W k t) ∧
    (shape W k ℓ t).2.1 = (W.drop t).take (e - t) := by
  have h1 : t ≤ nxt W k t := le_nxt t
  have h2 : nxt W k t ≤ runEnd W k ℓ (nxt W k t) := rho_mono _ (Nat.zero_le _)
  unfold shape
  split_ifs with hrep
  · refine ⟨runStart W k ℓ (nxt W k t), ?_, runStart_le_runEnd hrep, rfl⟩
    exact le_trans h1 (rho_mono _ (Nat.zero_le _))
  · exact ⟨_, by omega, le_rfl, rfl⟩

/-- Lemma 7.2(b): for the group from `t` to `t'`, if `2 t' κ 2^{-ηn} ≤ 1` then
`m(t) |R| ≤ (4 t' κ + 4 · 2^{ηn/4}) 2^{-ηn} |x_0|`. -/
theorem ScaleOK.size_R (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {κ : ℝ}
    (hκ : ∀ e, |((b e / G.slope e : ℚ) : ℝ)| ≤ κ) {t : ℕ} (ht : t < W.length - k)
    (hsmall : 2 * (runEnd W k ℓ (nxt W k t) : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1) :
    |((G.invSlope (W.take t) * (G.tripleOf b (shape W k ℓ t)).1 : ℚ) : ℝ)| ≤
      (4 * (runEnd W k ℓ (nxt W k t) : ℝ) * κ + 4 * (2 : ℝ) ^ (η * n / 4)) *
        (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by
  obtain ⟨e, hte, het', hU⟩ := shape_U (W := W) (k := k) (ℓ := ℓ) t
  set t' := runEnd W k ℓ (nxt W k t)
  have hm : IsMarked W k (nxt W k t) := (nxt_spec ht).2.1
  have ht'T : t' ≤ W.length := by have := runEnd_le (ℓ := ℓ) hm.1; omega
  have hε : (0 : ℝ) < (2 : ℝ) ^ (-(η * n)) := by positivity
  have hκ0 : 0 ≤ κ := by
    rcases W with _ | ⟨e, W⟩
    · have := hs.k_lt; simp at this
    · exact le_trans (abs_nonneg _) (hκ e)
  have hsm : ∀ s : ℕ, s ≤ t' → 2 * (s : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1 := by
    intro s hs'
    have : (s : ℝ) ≤ t' := by exact_mod_cast hs'
    have : 2 * (s : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 2 * (t' : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) := by
      gcongr
    linarith
  obtain ⟨gt1, -⟩ := hs.branchConst_take_le hκ t (by omega) (hsm t (by omega))
  obtain ⟨ge1, me1⟩ := hs.branchConst_take_le hκ e (by omega) (hsm e het')
  have hQ := (hs.height_triple_Q hg ht).1
  have hQabs : |(((G.tripleOf b (shape W k ℓ t)).2.1 : ℚ) : ℝ)| ≤ 2 * (2 : ℝ) ^ (η * n / 4) :=
    le_trans (by exact_mod_cast abs_le_height _) hQ
  -- `m(t) R = g(w[0,e)) - g(w[0,t)) + m(e) Q^in`
  have hid : G.invSlope (W.take t) * (G.tripleOf b (shape W k ℓ t)).1 =
      G.branchConst b (W.take e) - G.branchConst b (W.take t) +
        G.invSlope (W.take e) * (G.tripleOf b (shape W k ℓ t)).2.1 := by
    rw [branchConst_take_add hte, invSlope_take_add hte, ← hU]
    unfold tripleOf
    split_ifs <;> ring
  rw [hid]
  push_cast
  have hme : (0 : ℝ) ≤ ((G.invSlope (W.take e) : ℚ) : ℝ) := by exact_mod_cast (G.invSlope_pos _).le
  have hx0 : 0 ≤ |((x 0 : ℚ) : ℝ)| := abs_nonneg _
  have hte' : (t : ℝ) ≤ t' := by exact_mod_cast (show t ≤ t' by omega)
  have het'' : (e : ℝ) ≤ t' := by exact_mod_cast het'
  calc |((G.branchConst b (W.take e) : ℚ) : ℝ) - ((G.branchConst b (W.take t) : ℚ) : ℝ) +
        ((G.invSlope (W.take e) : ℚ) : ℝ) * (((G.tripleOf b (shape W k ℓ t)).2.1 : ℚ) : ℝ)|
      ≤ |((G.branchConst b (W.take e) : ℚ) : ℝ)| + |((G.branchConst b (W.take t) : ℚ) : ℝ)| +
        ((G.invSlope (W.take e) : ℚ) : ℝ) * |(((G.tripleOf b (shape W k ℓ t)).2.1 : ℚ) : ℝ)| := by
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_of_nonneg hme]
        gcongr
        exact abs_sub _ _
    _ ≤ 2 * e * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| +
        2 * t * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| +
        (2 * |((x 0 : ℚ) : ℝ)| * (2 : ℝ) ^ (-(η * n))) * (2 * (2 : ℝ) ^ (η * n / 4)) := by
        gcongr
    _ ≤ _ := by
        have h1 : 2 * (e : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| ≤
            2 * (t' : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by gcongr
        have h2 : 2 * (t : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| ≤
            2 * (t' : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by gcongr
        nlinarith

/-- Lemma 7.2(c): for the group from `t` to `t'`, if `2 t' κ 2^{-ηn} ≤ 1` then
`m(t') |Q^out| ≤ 4 · 2^{ηn/4} 2^{-ηn} |x_0|`. -/
theorem ScaleOK.size_Qout (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {κ : ℝ}
    (hκ : ∀ e, |((b e / G.slope e : ℚ) : ℝ)| ≤ κ) {t : ℕ} (ht : t < W.length - k)
    (hsmall : 2 * (runEnd W k ℓ (nxt W k t) : ℝ) * κ * (2 : ℝ) ^ (-(η * n)) ≤ 1) :
    |((G.invSlope (W.take (runEnd W k ℓ (nxt W k t))) * (G.tripleOf b (shape W k ℓ t)).2.2 : ℚ)
        : ℝ)| ≤ 4 * (2 : ℝ) ^ (η * n / 4) * (2 : ℝ) ^ (-(η * n)) * |((x 0 : ℚ) : ℝ)| := by
  have hm : IsMarked W k (nxt W k t) := (nxt_spec ht).2.1
  have ht'T : runEnd W k ℓ (nxt W k t) ≤ W.length := by
    have := runEnd_le (ℓ := ℓ) hm.1; omega
  obtain ⟨-, me⟩ := hs.branchConst_take_le hκ _ ht'T hsmall
  have hQ := (hs.height_triple_Q hg ht).2
  have hQabs : |(((G.tripleOf b (shape W k ℓ t)).2.2 : ℚ) : ℝ)| ≤ 2 * (2 : ℝ) ^ (η * n / 4) :=
    le_trans (by exact_mod_cast abs_le_height _) hQ
  have hme : (0 : ℝ) ≤ ((G.invSlope (W.take (runEnd W k ℓ (nxt W k t))) : ℚ) : ℝ) := by
    exact_mod_cast (G.invSlope_pos _).le
  push_cast
  rw [abs_mul, abs_of_nonneg hme]
  calc _ ≤ (2 * |((x 0 : ℚ) : ℝ)| * (2 : ℝ) ^ (-(η * n))) * (2 * (2 : ℝ) ^ (η * n / 4)) := by
        gcongr
    _ = _ := by ring

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
