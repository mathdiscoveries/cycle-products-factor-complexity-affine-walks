/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyShapes
public import CycleProductsFactorComplexityAffineWalks.SyBranches
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The standing hypotheses at one scale (Sections 6.1 and 6.4)

`GlobalOK` collects the constants of the component fixed in Section 6.1: the finite set `S` of
primes, the weights `λ` with the linear growth (1.2) of Lemma 1.4, and an integer `h` with
`2 H(a_e) H(b_e) ≤ h` for every edge (it plays the role of `2^{h_1}` in Lemma 6.1).

`ScaleOK` collects what is known at one scale `i`: the walk `w^{(i)}` with its states and
(R1), (R2) in the form (6.4); the order `k` of Lemma 5.2(b) with its bounds; the threshold
`ℓ` between short and long arcs; and two inequalities that hold for all large scales:
`h^{2βℓ} ≤ 2^{ηn/4}` (the anchors are much smaller than the states) and `ηn ≥ 2`.

The basic consequences: states are nonzero, the heights of states (from (6.3) and Lemma 6.1),
and the separation of states from anchors used in Lemma 6.3(b).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- The constants of the component (Section 6.1): `S`, the weights `λ` with linear growth
(Lemma 1.4), and `h ≥ 1` with `2 H(a_e) H(b_e) ≤ h`. -/
structure GlobalOK (G : SlopeGraph.{u, v} V E) (wv : V) (b : E → ℚ) (S : Finset ℕ)
    (lam : ℕ → ℝ) (cg Cg : ℝ) (h : ℕ) : Prop where
  cg_pos : 0 < cg
  lam_nonneg : ∀ p ∈ S, 0 ≤ lam p
  primes : ∀ p ∈ S, p.Prime
  lin : ∀ W : List E, G.IsWalk W → (∀ e ∈ W, G.InComp wv e) →
    cg * (W.length : ℝ) - Cg ≤ ∑ p ∈ S, lam p * ((padicValRat p ((W.map G.slope).prod)⁻¹ : ℤ) : ℝ)
  one_le_h : 1 ≤ h
  hh : ∀ e, 2 * height (G.slope e) * height (b e) ≤ h
  slope_unit : ∀ e, IsSUnit S (G.slope e)
  b_int : ∀ e, IsSInt S (b e)

/-- The data at one scale (Sections 6.1 and 6.4): the walk `W` with states `x`, (R1)–(R2) for
the factor length `n`, the order `k` with `n / 2 ≤ k ≤ n` and the bounds of Lemma 5.2(b)
(`β` marks, `β'` transitions from marks, `p_W(k) ≤ L k`), the threshold `ℓ` of
`FG.exists_short_long`, and the two inequalities valid at large scales. -/
structure ScaleOK [DecidableEq E] (G : SlopeGraph.{u, v} V E) (wv : V) (b : E → ℚ)
    (B B₁ η : ℝ) (h β β' L D : ℕ) (W : List E) (x : ℕ → ℚ) (n k ℓ : ℕ) : Prop where
  isWalk : G.IsWalk W
  inComp : ∀ e ∈ W, G.InComp wv e
  states : G.States b W x
  R1 : |((x 0 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (B₁ * (n : ℝ))
  R2 : ∀ s, s ≤ W.length → (2 : ℝ) ^ (η * (n : ℝ)) ≤ |((x s : ℚ) : ℝ)| ∧
    (((x s).den : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n : ℝ))
  one_le_k : 1 ≤ k
  k_le_n : k ≤ n
  n_le : n ≤ 2 * k
  k_lt : k < W.length
  marks_le : (FG.marks W k).card ≤ β
  trMarks_le : (FG.trMarks W k).card ≤ β'
  facs_le : (FG.facs W k).card ≤ L * k
  two_βℓ : 2 * β * ℓ ≤ k
  gap : ∀ r, FG.IsMarked W k r → r < W.length - k →
    FG.nxt W k r - r ≤ ℓ ∨ k < (FG.nxt W k r - r) * D ^ β'
  sep : (h : ℝ) ^ (2 * β * ℓ) ≤ (2 : ℝ) ^ (η * (n : ℝ) / 4)
  large : 2 ≤ η * (n : ℝ)

variable [DecidableEq E] {G : SlopeGraph.{u, v} V E} {wv : V} {b : E → ℚ} {B B₁ η : ℝ}
  {h β β' L D : ℕ} {W : List E} {x : ℕ → ℚ} {n k ℓ : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

/-- `log₂ h`, the exponent used here in place of the constant `h_1` of Section 6.1. -/
noncomputable def hlog (h : ℕ) : ℝ := Real.logb 2 h

omit [DecidableEq E] in
/-- `h^m = 2^{m log₂ h}`, to turn the heights of Lemma 6.1 into powers of `2`. -/
theorem pow_eq_two_rpow {h : ℕ} (hh : 1 ≤ h) (m : ℕ) :
    (h : ℝ) ^ m = (2 : ℝ) ^ (hlog h * m) := by
  rw [Real.rpow_mul (by norm_num), hlog, Real.rpow_logb (by norm_num) (by norm_num)
    (by exact_mod_cast hh), Real.rpow_natCast]

omit [DecidableEq E] in
/-- `log₂ h ≥ 0`. -/
theorem hlog_nonneg {h : ℕ} (hh : 1 ≤ h) : 0 ≤ hlog h :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast hh)

/-- (R2): states are nonzero. -/
theorem ScaleOK.x_ne_zero (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {s : ℕ}
    (hsT : s ≤ W.length) : x s ≠ 0 := by
  intro h0
  have := (hs.R2 s hsT).1
  rw [h0] at this
  simp at this
  exact absurd this (not_le.2 (by positivity))

/-- The height of the initial state, from (R1), (R2) and Lemma 3.1(a):
`H(x_0) ≤ 2^{(B + B₁) n}`. -/
theorem ScaleOK.height_x0 (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) (hB₁ : 0 ≤ B₁) :
    (height (x 0) : ℝ) ≤ (2 : ℝ) ^ ((B + B₁) * n) := by
  have e : (height (x 0) : ℝ) = ((x 0).den : ℝ) * max 1 |((x 0 : ℚ) : ℝ)| := by
    have := congrArg (fun q : ℚ => (q : ℝ)) (height_eq_den_mul (x 0))
    push_cast at this
    exact this
  rw [e, add_mul, Real.rpow_add (by norm_num)]
  refine mul_le_mul (hs.R2 0 (Nat.zero_le _)).2 (max_le ?_ hs.R1) (by positivity)
    (by positivity)
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- The heights of the states, from (6.3) and Lemma 6.1:
`H(x_s) ≤ 2^{1 + (B + B₁) n + 2 s log₂ h}`. -/
theorem ScaleOK.height_x (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB₁ : 0 ≤ B₁) {s : ℕ} (hsT : s ≤ W.length) :
    (height (x s) : ℝ) ≤ (2 : ℝ) ^ (1 + (B + B₁) * n + hlog h * (2 * s)) := by
  have hx := hs.states.eq_branch s 0 (by omega)
  simp only [List.drop_zero, Nat.zero_add] at hx
  set U := W.take s
  have hU : U.length = s := by simp [U]; omega
  have hM := G.invSlope_pos U
  have hxs : x s = (x 0 - G.branchConst b U) / G.invSlope U := by
    rw [hx, branch]; field_simp; ring
  have ha : ∀ e, height (G.slope e) ≤ h := fun e => by
    have := hg.hh e; have := one_le_height (b e); nlinarith
  have h1 : height (x s) ≤ 2 * height (x 0) * (h ^ s * h ^ s) := by
    rw [hxs]
    calc height ((x 0 - G.branchConst b U) / G.invSlope U)
        ≤ height (x 0 - G.branchConst b U) * height (G.invSlope U) := height_div_le _ _
      _ ≤ (2 * height (x 0) * height (G.branchConst b U)) * height (G.invSlope U) :=
          Nat.mul_le_mul_right _ (height_sub_le _ _)
      _ ≤ (2 * height (x 0) * h ^ s) * h ^ s := by
          rw [← hU]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (height_branchConst_le hg.hh U))
            (height_invSlope_le ha U)
      _ = 2 * height (x 0) * (h ^ s * h ^ s) := by ring
  have h1' : (height (x s) : ℝ) ≤ 2 * height (x 0) * ((h : ℝ) ^ s * (h : ℝ) ^ s) := by
    exact_mod_cast h1
  have hP : (h : ℝ) ^ s * (h : ℝ) ^ s = (2 : ℝ) ^ (hlog h * (2 * (s : ℝ))) := by
    rw [← pow_add, pow_eq_two_rpow hg.one_le_h]; push_cast; ring_nf
  have hR : (2 : ℝ) ^ (1 + (B + B₁) * n + hlog h * (2 * (s : ℝ))) =
      2 * (2 : ℝ) ^ ((B + B₁) * n) * (2 : ℝ) ^ (hlog h * (2 * (s : ℝ))) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  rw [hR]
  rw [hP] at h1'
  have := hs.height_x0 hB₁
  have : (0 : ℝ) ≤ (2 : ℝ) ^ (hlog h * (2 * (s : ℝ))) := by positivity
  nlinarith

/-- Lemma 6.2(a) in the scale's terms: an anchor of a word of length `≤ βℓ` has height at most
`2 h^{2βℓ} ≤ 2^{1 + ηn/4}`. -/
theorem ScaleOK.height_anchor (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {Z : List E} (hZ : Z.length ≤ β * ℓ) :
    (height (G.anchor b Z) : ℝ) ≤ 2 * (2 : ℝ) ^ (η * n / 4) := by
  have h1 := height_anchor_le hg.hh Z
  have h2 : h ^ (2 * Z.length) ≤ h ^ (2 * β * ℓ) :=
    Nat.pow_le_pow_right hg.one_le_h (by nlinarith)
  have h3 : (height (G.anchor b Z) : ℝ) ≤ 2 * (h : ℝ) ^ (2 * β * ℓ) := by
    have : height (G.anchor b Z) ≤ 2 * h ^ (2 * β * ℓ) := le_trans h1 (by omega)
    exact_mod_cast this
  linarith [hs.sep]

/-- Separation of states and anchors (the first step of Lemma 6.3(b)): `x_s ≠ Q(Z)` for an
anchor of a word of length `≤ βℓ`, since `|Q(Z)| ≤ 2^{1 + ηn/4} < 2^{ηn} ≤ |x_s|`. -/
theorem ScaleOK.x_ne_anchor (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {Z : List E} (hZ : Z.length ≤ β * ℓ) {s : ℕ}
    (hsT : s ≤ W.length) : x s - G.anchor b Z ≠ 0 := by
  intro h0
  have heq : x s = G.anchor b Z := by linarith
  have h1 := hs.height_anchor hg hZ
  have h2 : |((G.anchor b Z : ℚ) : ℝ)| ≤ height (G.anchor b Z) := by
    have := abs_le_height (G.anchor b Z)
    exact_mod_cast this
  have h3 := (hs.R2 s hsT).1
  rw [heq] at h3
  have h4 : 2 * (2 : ℝ) ^ (η * n / 4) < (2 : ℝ) ^ (η * n) := by
    have : (2 : ℝ) ^ (η * n) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (η * n / 4) *
        (2 : ℝ) ^ (η * n * 3 / 4 - 1) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [this, Real.rpow_one]
    have : 1 < (2 : ℝ) ^ (η * n * 3 / 4 - 1) :=
      Real.one_lt_rpow (by norm_num) (by linarith [hs.large])
    have : 0 < (2 : ℝ) ^ (η * n / 4) := by positivity
    nlinarith
  linarith

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
