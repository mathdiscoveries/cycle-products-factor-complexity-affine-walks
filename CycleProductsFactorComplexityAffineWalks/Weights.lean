/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Component
public import CycleProductsFactorComplexityAffineWalks.WtWeights
public import CycleProductsFactorComplexityAffineWalks.WtGrowth
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Weights and linear growth (Section 1)

Lemmas 1.3 and 1.4 of the written proof: under (I), the component of a vertex `w` carries
weights `λ_p ≥ 0` on a finite set `P` of primes, containing every prime of a slope, such that
`∑_p λ_p v_p(M(W)) ≥ c |W| - C` for every walk `W` in the component, with `c > 0`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Lemma 1.4 (linear growth), with the weights of Lemma 1.3. -/
theorem exists_linear_growth [Fintype V] [Fintype E] (G : SlopeGraph.{u, v} V E)
    (hI : G.CondI) (w : V) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ∃ (lam : ℕ → ℝ) (c C : ℝ), 0 < c ∧ (∀ p ∈ P, 0 ≤ lam p) ∧
      ∀ W : List E, G.IsWalk W → (∀ e ∈ W, G.InComp w e) →
        c * (W.length : ℝ) - C ≤
          ∑ p ∈ P, lam p * ((padicValRat p ((W.map G.slope).prod)⁻¹ : ℤ) : ℝ) := by
  classical
  obtain ⟨x, hx0, hxC⟩ := wt_exists_weights G hI w P hslope
  set lam : ℕ → ℝ := fun p => (x p : ℝ) with hlam
  set φ : E → ℝ := fun e => ∑ p ∈ P, lam p * ((padicValRat p (G.slope e)⁻¹ : ℤ) : ℝ) with hφ
  -- the weighted valuation of `M(W)` is additive over the edges of `W`
  have hsumeq : ∀ W : List E,
      ∑ p ∈ P, lam p * ((padicValRat p ((W.map G.slope).prod)⁻¹ : ℤ) : ℝ) = (W.map φ).sum := by
    intro W
    induction W with
    | nil => simp
    | cons e W ih =>
      rw [List.map_cons (f := φ), List.sum_cons, ← ih, hφ]
      beta_reduce
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Fact.mk (hP p hp)
      have h1 : G.slope e ≠ 0 := (G.slope_pos e).ne'
      have h2 : (W.map G.slope).prod ≠ 0 :=
        (List.prod_pos fun a ha => by
          obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
          exact G.slope_pos f).ne'
      rw [List.map_cons, List.prod_cons, mul_inv, padicValRat.mul (inv_ne_zero h1) (inv_ne_zero h2)]
      push_cast
      ring
  -- simple cycles of the component have positive weight, bounded below by some `δ > 0`
  set T : Set (List E) := {C | G.IsSimpleCycle C ∧ ∀ e ∈ C, G.InComp w e} with hT
  have hTfin : T.Finite := wt_finite_simpleCycles (G := G) (G.InComp w)
  have hgpos : ∀ C ∈ T, 0 < (C.map φ).sum := by
    intro C hC
    rw [← hsumeq]
    have h := hxC C hC.1 hC.2
    have h' : (0 : ℝ) < ((∑ p ∈ P, x p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) :
        ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ C ∈ T, δ ≤ (C.map φ).sum := by
    by_cases hTne : T.Nonempty
    · obtain ⟨C₀, hC₀, hmin⟩ := Set.exists_min_image T (fun C => (C.map φ).sum) hTfin hTne
      exact ⟨_, hgpos C₀ hC₀, hmin⟩
    · exact ⟨1, one_pos, fun C hC => absurd ⟨C, hC⟩ hTne⟩
  -- a bound on the edge weights
  set K : ℝ := ∑ e, |φ e| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun e _ => abs_nonneg _
  have hKe : ∀ e, |φ e| ≤ K := fun e =>
    Finset.single_le_sum (f := fun e => |φ e|) (fun e _ => abs_nonneg _) (Finset.mem_univ e)
  have hgrowth := wt_linear_growth (G := G) (G.InComp w) φ δ K hδ hK0 hKe
    fun C hC hCw => hδC C ⟨hC, hCw⟩
  refine ⟨lam, δ / ((Fintype.card V : ℝ) + 1), δ + ((Fintype.card V : ℝ) + 1) * K,
    by positivity, fun p hp => by simpa [hlam] using hx0 p hp, fun W hW hWc => ?_⟩
  rw [hsumeq]
  exact hgrowth W hW hWc

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
