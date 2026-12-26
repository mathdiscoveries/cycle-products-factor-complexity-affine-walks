/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Heights
public import CycleProductsFactorComplexityAffineWalks.Walks
public import CycleProductsFactorComplexityAffineWalks.Component
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inverse branches and anchors (Sections 6.2 and 6.3)

For a walk `W = e₀ ⋯ e_{m-1}`, the inverse branch `I_W(z) = g(W) + M(W) z` with
`M(W) = a(W)^{-1}` and `g(W)` as in (6.1), defined here by the recursion
`g(e W) = (g(W) - b_e) / a_e`. The identities (6.2) and (6.3), Lemma 6.1 (in the form
`H(M(W)), H(g(W)) ≤ h^{|W|}` for a natural number `h` with `2 H(a_e) H(b_e) ≤ h` for every edge,
and `M(W) ∈ U_S^+`, `g(W) ∈ ℤ_S` when all slopes are positive `S`-units and all translations are
`S`-integers), the consequence `M(Z) ≠ 1` of Lemma 1.5 for nonempty closed walks `Z` of the
component (derived from linear growth, `invSlope_ne_one`), and Lemma 6.2 on anchors
`Q(Z) = g(Z) / (1 - M(Z))`, for `M(Z) ≠ 1` where fixed points are concerned.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (b : E → ℚ)

/-- The inverse slope `M(W) = a(W)^{-1}` of a word of edges. -/
def invSlope (W : List E) : ℚ := ((W.map G.slope).prod)⁻¹

/-- The constant term `g(W)` of the inverse branch `I_W` (6.1). -/
def branchConst (W : List E) : ℚ := W.foldr (fun e acc => (acc - b e) / G.slope e) 0

/-- The inverse branch `I_W(z) = g(W) + M(W) z`. -/
def branch (W : List E) (z : ℚ) : ℚ := G.branchConst b W + G.invSlope W * z

/-- The anchor `Q(Z) = g(Z) / (1 - M(Z))`, the fixed point of `I_Z` when `M(Z) ≠ 1`. -/
def anchor (Z : List E) : ℚ := G.branchConst b Z / (1 - G.invSlope Z)

variable {G b}

/-- `M` of the empty word (base case of (6.2)). -/
@[simp] theorem invSlope_nil : G.invSlope [] = 1 := by simp [invSlope]

/-- `g` of the empty word (base case of (6.2)). -/
@[simp] theorem branchConst_nil : G.branchConst b [] = 0 := rfl

/-- The recursion for `M`. -/
theorem invSlope_cons (e : E) (W : List E) : G.invSlope (e :: W) = G.invSlope W / G.slope e := by
  simp [invSlope, div_eq_mul_inv, mul_comm]

/-- The recursion for `g`. -/
theorem branchConst_cons (e : E) (W : List E) :
    G.branchConst b (e :: W) = (G.branchConst b W - b e) / G.slope e := rfl

/-- (6.2) for `M`. -/
theorem invSlope_append (W W' : List E) : G.invSlope (W ++ W') = G.invSlope W * G.invSlope W' := by
  simp [invSlope, mul_comm]

/-- (6.2) for `g`: `g(W W') = g(W) + M(W) g(W')`. -/
theorem branchConst_append (W W' : List E) :
    G.branchConst b (W ++ W') = G.branchConst b W + G.invSlope W * G.branchConst b W' := by
  induction W with
  | nil => simp
  | cons e W ih =>
    rw [List.cons_append, branchConst_cons, ih, branchConst_cons, invSlope_cons]
    have := (G.slope_pos e).ne'
    field_simp
    ring

/-- `M(W) > 0`. -/
theorem invSlope_pos (W : List E) : 0 < G.invSlope W :=
  inv_pos.2 (List.prod_pos fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact G.slope_pos e)

/-- `I_{WW'} = I_W ∘ I_{W'}`. -/
theorem branch_append (W W' : List E) (z : ℚ) :
    G.branch b (W ++ W') z = G.branch b W (G.branch b W' z) := by
  simp only [branch, branchConst_append, invSlope_append]
  ring

/-- The empty branch is the identity (base case of (6.2)). -/
@[simp] theorem branch_nil (z : ℚ) : G.branch b [] z = z := by simp [branch]

/-- The recursion for `I_W`. -/
theorem branch_cons (e : E) (W : List E) (z : ℚ) :
    G.branch b (e :: W) z = (G.branch b W z - b e) / G.slope e := by
  simp only [branch, branchConst_cons, invSlope_cons]
  ring

/-- (6.3): along states, `x_s = I_{w[s, s+d)}(x_{s+d})`. -/
theorem States.eq_branch {w : List E} {x : ℕ → ℚ} (hx : G.States b w x) :
    ∀ d s, s + d ≤ w.length → x s = G.branch b ((w.drop s).take d) (x (s + d))
  | 0, s, _ => by simp
  | d + 1, s, hs => by
    have hlt : s < w.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, branch_cons,
      ← show s + 1 + d = s + (d + 1) by ring, ← hx.eq_branch d (s + 1) (by omega), hx s hlt]
    have := (G.slope_pos w[s]).ne'
    field_simp
    ring

/-! ### Lemma 6.1: heights and integrality -/

/-- Lemma 6.1, heights of `M`: if `H(a_e) ≤ h` for all edges then `H(M(W)) ≤ h^{|W|}`. -/
theorem height_invSlope_le {h : ℕ} (hh : ∀ e, height (G.slope e) ≤ h) (W : List E) :
    height (G.invSlope W) ≤ h ^ W.length := by
  induction W with
  | nil => simpa using (height_natCast 1).le
  | cons e W ih =>
    rw [invSlope_cons, List.length_cons, pow_succ]
    exact le_trans (height_div_le _ _) (Nat.mul_le_mul ih (hh e))

/-- Lemma 6.1, heights of `g`: if `2 H(a_e) H(b_e) ≤ h` for all edges then
`H(g(W)) ≤ h^{|W|}`. -/
theorem height_branchConst_le {h : ℕ} (hh : ∀ e, 2 * height (G.slope e) * height (b e) ≤ h)
    (W : List E) : height (G.branchConst b W) ≤ h ^ W.length := by
  induction W with
  | nil => simp [height_zero]
  | cons e W ih =>
    rw [branchConst_cons, List.length_cons, pow_succ]
    calc height ((G.branchConst b W - b e) / G.slope e)
        ≤ height (G.branchConst b W - b e) * height (G.slope e) := height_div_le _ _
      _ ≤ (2 * height (G.branchConst b W) * height (b e)) * height (G.slope e) :=
          Nat.mul_le_mul_right _ (height_sub_le _ _)
      _ = height (G.branchConst b W) * (2 * height (G.slope e) * height (b e)) := by ring
      _ ≤ h ^ W.length * h := Nat.mul_le_mul ih (hh e)

/-- Lemma 6.1: `M(W) ∈ U_S^+` when all slopes are positive `S`-units. -/
theorem isSUnit_invSlope {S : Finset ℕ} (hS : ∀ e, IsSUnit S (G.slope e)) (W : List E) :
    IsSUnit S (G.invSlope W) := by
  induction W with
  | nil => simpa using isSUnit_one
  | cons e W ih => rw [invSlope_cons]; exact ih.div (hS e)

/-- Lemma 6.1: `g(W) ∈ ℤ_S` when all slopes are positive `S`-units and all translations are
`S`-integers. -/
theorem isSInt_branchConst {S : Finset ℕ} (hS : ∀ e, IsSUnit S (G.slope e))
    (hb : ∀ e, IsSInt S (b e)) (W : List E) : IsSInt S (G.branchConst b W) := by
  induction W with
  | nil => simpa using isSInt_intCast (S := S) 0
  | cons e W ih =>
    rw [branchConst_cons, div_eq_mul_inv]
    exact (ih.sub (hb e)).mul (hS e).inv.isSInt

/-! ### Lemma 1.5 for closed walks of the component -/

/-- A closed walk `Z` (given as `Z Z` being a walk) has all its powers walks. -/
theorem isWalk_flatten_replicate {Z : List E} (hZ : G.IsWalk (Z ++ Z)) (m : ℕ) :
    G.IsWalk (List.replicate m Z).flatten := by
  have hZ1 : G.IsWalk Z := (List.isChain_append.1 hZ).1
  have hjoin := (List.isChain_append.1 hZ).2.2
  induction m with
  | zero => exact List.IsChain.nil
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine List.isChain_append.2 ⟨hZ1, ih, fun x hx y hy => ?_⟩
    rcases m with _ | m
    · simp at hy
    · rw [List.replicate_succ, List.flatten_cons] at hy
      rcases Z with _ | ⟨z, Z⟩
      · simp at hx
      · simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        exact hjoin x hx y (by simp [hy])

/-- Lemma 1.5 (from linear growth): under (I), a nonempty closed walk `Z` of the component has
`M(Z) ≠ 1`. Here closedness is expressed by `Z Z` being a walk, and the linear growth of
Lemma 1.4 is applied to the powers `Z^m`, whose inverse slopes would all be `1`. -/
theorem invSlope_ne_one {w : V} {P : Finset ℕ} {lam : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlin : ∀ W : List E, G.IsWalk W → (∀ e ∈ W, G.InComp w e) →
      c * (W.length : ℝ) - C ≤
        ∑ p ∈ P, lam p * ((padicValRat p ((W.map G.slope).prod)⁻¹ : ℤ) : ℝ))
    {Z : List E} (hne : Z ≠ []) (hZ : G.IsWalk (Z ++ Z)) (hcomp : ∀ e ∈ Z, G.InComp w e) :
    G.invSlope Z ≠ 1 := by
  intro h1
  obtain ⟨m, hm⟩ := exists_nat_gt (C / c)
  have hW := hlin _ (isWalk_flatten_replicate hZ m) (fun e he => by
    obtain ⟨Z', hZ', he'⟩ := List.mem_flatten.1 he
    rw [List.eq_of_mem_replicate hZ'] at he'
    exact hcomp e he')
  have hM : ((((List.replicate m Z).flatten).map G.slope).prod)⁻¹ = 1 := by
    have : G.invSlope (List.replicate m Z).flatten = 1 := by
      clear hm hW
      induction m with
      | zero => simp
      | succ m ih => rw [List.replicate_succ, List.flatten_cons, invSlope_append, h1, ih, one_mul]
    exact this
  rw [hM] at hW
  simp only [padicValRat.one, Int.cast_zero, mul_zero, sum_const_zero] at hW
  have hlen : (m : ℝ) ≤ ((List.replicate m Z).flatten.length : ℝ) := by
    have : m ≤ ((List.replicate m Z).flatten).length := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have : 1 ≤ Z.length := List.length_pos_of_ne_nil hne
      nlinarith
    exact_mod_cast this
  have : C < c * m := by rwa [div_lt_iff₀ hc, mul_comm] at hm
  nlinarith

/-! ### Lemma 6.2: anchors -/

/-- `Q(Z)` is a fixed point of `I_Z` when `M(Z) ≠ 1`. -/
theorem branch_anchor {Z : List E} (h : G.invSlope Z ≠ 1) :
    G.branch b Z (G.anchor b Z) = G.anchor b Z := by
  have : 1 - G.invSlope Z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [branch, anchor]
  field_simp
  ring

/-- The fixed point of `I_Z` is unique when `M(Z) ≠ 1`. -/
theorem eq_anchor_of_branch {Z : List E} (h : G.invSlope Z ≠ 1) {y : ℚ}
    (hy : G.branch b Z y = y) : y = G.anchor b Z := by
  have h' : 1 - G.invSlope Z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  simp only [branch] at hy
  simp only [anchor]
  field_simp
  linarith

/-- Lemma 6.2(b), in the form used: `I_{Z^c}` fixes `Q(Z)`. -/
theorem branch_replicate_anchor {Z : List E} (h : G.invSlope Z ≠ 1) (c : ℕ) :
    G.branch b (List.replicate c Z).flatten (G.anchor b Z) = G.anchor b Z := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.replicate_succ, List.flatten_cons, branch_append, ih, branch_anchor h]

/-- Lemma 6.2(c): for `Z = Z' Z''` with `M(Z) ≠ 1` and `V = Z^c Z'`,
`I_V(z) = Q(Z) + M(V) (z - Q(Z'' Z'))`. -/
theorem branch_rotate {Z' Z'' : List E} (h : G.invSlope (Z' ++ Z'') ≠ 1) (c : ℕ) (z : ℚ) :
    G.branch b ((List.replicate c (Z' ++ Z'')).flatten ++ Z') z =
      G.anchor b (Z' ++ Z'') + G.invSlope ((List.replicate c (Z' ++ Z'')).flatten ++ Z') *
        (z - G.anchor b (Z'' ++ Z')) := by
  have h' : G.invSlope (Z'' ++ Z') ≠ 1 := by
    rwa [invSlope_append, mul_comm, ← invSlope_append]
  set P := G.anchor b (Z'' ++ Z')
  have hy : G.branch b Z' P = G.anchor b (Z' ++ Z'') := by
    refine eq_anchor_of_branch h ?_
    rw [branch_append, ← branch_append Z'' Z' P, branch_anchor h']
  have hV : G.branch b ((List.replicate c (Z' ++ Z'')).flatten ++ Z') P =
      G.anchor b (Z' ++ Z'') := by
    rw [branch_append, hy, branch_replicate_anchor h]
  rw [← hV]
  simp only [branch]
  ring

/-- Lemma 6.2(a): `H(Q(Z)) ≤ 2 h^{2|Z|}`. -/
theorem height_anchor_le {h : ℕ} (hh : ∀ e, 2 * height (G.slope e) * height (b e) ≤ h)
    (Z : List E) : height (G.anchor b Z) ≤ 2 * h ^ (2 * Z.length) := by
  have ha : ∀ e, height (G.slope e) ≤ h := fun e => by
    have := hh e; have := one_le_height (b e); nlinarith
  unfold anchor
  calc height (G.branchConst b Z / (1 - G.invSlope Z))
      ≤ height (G.branchConst b Z) * height (1 - G.invSlope Z) := height_div_le _ _
    _ ≤ height (G.branchConst b Z) * (2 * height 1 * height (G.invSlope Z)) :=
        Nat.mul_le_mul_left _ (height_sub_le _ _)
    _ ≤ h ^ Z.length * (2 * 1 * h ^ Z.length) := by
        refine Nat.mul_le_mul (height_branchConst_le hh Z) (Nat.mul_le_mul ?_ ?_)
        · simpa using (height_natCast 1).le
        · exact height_invSlope_le ha Z
    _ = 2 * h ^ (2 * Z.length) := by ring

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
