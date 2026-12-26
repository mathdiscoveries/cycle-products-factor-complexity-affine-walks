/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.WtCycles
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Linear growth of an additive edge weight (Lemma 1.4)

Lemma 1.4 of the written proof, for an arbitrary real edge weight `φ`: if every simple cycle whose
edges satisfy a predicate `Q` (for us: lie in one component) has weight at least `δ > 0`, and
`|φ e| ≤ K` for every edge, with `K ≥ 0`, then every walk `W` using only such edges has weight at
least `δ / (|V| + 1) * |W| - (δ + (|V| + 1) K)`.

The written proof decomposes `W` at once into a simple path and simple cycles (Lemma 1.1); here
we erase one simple cycle at a time (by strong induction on `|W|`), which avoids the bookkeeping
of the decomposition. We divide by `|V| + 1` instead of `h_H` so that the constant is positive
even for an empty vertex type.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v} {G : SlopeGraph.{u, v} V E}

/-- The trivial bound `φ(W) ≥ -|W| K`, used for the short walks left at the end of the cycle
erasing in Lemma 1.4 (the term `max_P |λ · d(P)|` of the written proof). -/
theorem wt_sum_ge_neg_length (φ : E → ℝ) (K : ℝ) (hK : ∀ e, |φ e| ≤ K) (W : List E) :
    -((W.length : ℝ) * K) ≤ (W.map φ).sum := by
  induction W with
  | nil => simp
  | cons e W ih =>
    have := neg_abs_le (φ e)
    have := hK e
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

/-- **Lemma 1.4** (linear growth) for an additive edge weight `φ`: cycle erasing turns the lower
bound `δ` on simple cycles into the linear lower bound `c |W| - C` on walks. -/
theorem wt_linear_growth [Fintype V] (Q : E → Prop) (φ : E → ℝ) (δ K : ℝ) (hδ : 0 < δ)
    (hK0 : 0 ≤ K) (hK : ∀ e, |φ e| ≤ K)
    (hcyc : ∀ C, G.IsSimpleCycle C → (∀ e ∈ C, Q e) → δ ≤ (C.map φ).sum) :
    ∀ W : List E, G.IsWalk W → (∀ e ∈ W, Q e) →
      δ / ((Fintype.card V : ℝ) + 1) * (W.length : ℝ) -
          (δ + ((Fintype.card V : ℝ) + 1) * K) ≤ (W.map φ).sum := by
  set n : ℝ := (Fintype.card V : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  intro W
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | _ L ih =>
    intro hW hQ
    by_cases hshort : L ≤ Fintype.card V
    · -- a short walk
      have h1 := wt_sum_ge_neg_length φ K hK W
      rw [hlen] at h1
      have hL : (L : ℝ) ≤ n - 1 := by
        rw [hn]; simp only [add_sub_cancel_right]; exact_mod_cast hshort
      have h2 : δ / n * (L : ℝ) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
        nlinarith
      have h3 : (L : ℝ) * K ≤ n * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      linarith
    · -- erase one simple cycle
      push Not at hshort
      obtain ⟨W₁, C, W₂, hEq, hC, hW'⟩ := wt_exists_cycle_split hW (hlen ▸ hshort)
      have hCpos : 0 < C.length := List.length_pos_iff.2 hC.1
      have hClen := hC.wt_length_le
      have hlen' : (W₁ ++ W₂).length + C.length = L := by
        rw [← hlen, hEq]; simp only [List.length_append]; omega
      have hQ' : ∀ e ∈ W₁ ++ W₂, Q e := fun e he => hQ e (by
        rw [hEq]; simp only [List.mem_append] at he ⊢; tauto)
      have hQC : ∀ e ∈ C, Q e := fun e he => hQ e (by rw [hEq]; simp [he])
      have ih' := ih _ (by omega) (W₁ ++ W₂) rfl hW' hQ'
      have hcy := hcyc C hC hQC
      have hsum : (W.map φ).sum = ((W₁ ++ W₂).map φ).sum + (C.map φ).sum := by
        rw [hEq]; simp only [List.map_append, List.sum_append]; ring
      have hLr : (L : ℝ) = ((W₁ ++ W₂).length : ℝ) + (C.length : ℝ) := by
        rw [← hlen']; push_cast; ring
      have hCr : (C.length : ℝ) ≤ n := by
        rw [hn]; have : (C.length : ℝ) ≤ Fintype.card V := by exact_mod_cast hClen
        linarith
      have h4 : δ / n * (C.length : ℝ) ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
        nlinarith
      rw [hsum, hLr, mul_add]
      linarith

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
