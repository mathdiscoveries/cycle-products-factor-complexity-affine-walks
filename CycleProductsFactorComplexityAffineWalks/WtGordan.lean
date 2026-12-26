/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Gordan's theorem of the alternative over `ℚ`

Section 1.2 of the written proof uses Gordan's theorem: for finitely many rational vectors
`N i` (`i ∈ s`), either some rational `x` has `N i ⬝ᵥ x > 0` for every `i ∈ s`, or some
nonnegative rational combination `∑ y i • N i`, not all coefficients zero, vanishes.

The proof here is by induction on the set of rows (a Fourier–Motzkin style elimination of the
new row), which works over `ℚ` directly and needs no topology or separation theorem.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

/-- A small positive perturbation keeps finitely many strict inequalities: this is the step
"`t` small enough" in the induction proving Gordan's theorem. The explicit choice is
`δ = 1 / (1 + ∑ |g i| / f i)`. -/
theorem wt_exists_small_pos {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ : ℚ, 0 < δ ∧ ∀ i ∈ s, 0 < f i + δ * g i := by
  set S := ∑ i ∈ s, |g i| / f i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (hf i hi).le
  have hpos : 0 < 1 + S := by linarith
  refine ⟨1 / (1 + S), by positivity, fun i hi => ?_⟩
  have hfi := hf i hi
  have h1 : |g i| / f i ≤ S :=
    Finset.single_le_sum (f := fun i => |g i| / f i)
      (fun j hj => div_nonneg (abs_nonneg _) (hf j hj).le) hi
  have h2 : |g i| ≤ S * f i := (div_le_iff₀ hfi).1 h1
  have h3 : -|g i| ≤ g i := neg_abs_le _
  have key : (f i + 1 / (1 + S) * g i) * (1 + S) = f i * (1 + S) + g i := by
    field_simp
  have h4 : 0 < (f i + 1 / (1 + S) * g i) * (1 + S) := by rw [key]; nlinarith
  exact pos_of_mul_pos_left h4 hpos.le

/-- **Gordan's theorem of the alternative** over `ℚ` (Section 1.2): for rows `N i`, `i ∈ s`,
either a rational vector `x` has `N i ⬝ᵥ x > 0` for all `i ∈ s`, or there are rationals
`y i ≥ 0` (`i ∈ s`), not all zero, with `∑_{i ∈ s} y i • N i = 0`. -/
theorem wt_gordan {ι κ : Type*} [Fintype κ] (s : Finset ι) (N : ι → κ → ℚ) :
    (∃ x : κ → ℚ, ∀ i ∈ s, 0 < N i ⬝ᵥ x) ∨
      (∃ y : ι → ℚ, (∀ i ∈ s, 0 ≤ y i) ∧ (∃ i ∈ s, 0 < y i) ∧ ∑ i ∈ s, y i • N i = 0) := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty => exact Or.inl ⟨0, by simp⟩
  | insert a s ha ih =>
    rcases ih N with ⟨x₀, hx₀⟩ | ⟨y, hy0, ⟨j, hj, hyj⟩, hysum⟩
    swap
    · -- a certificate for the old rows, extended by `0`
      right
      refine ⟨fun i => if i = a then 0 else y i, ?_, ⟨j, Finset.mem_insert_of_mem hj, ?_⟩, ?_⟩
      · intro i hi
        by_cases hia : i = a
        · simp [hia]
        · simp only [ite_eq_right hia]
          exact hy0 i ((Finset.mem_insert.1 hi).resolve_left hia)
      · simp only [ite_eq_right (show j ≠ a by rintro rfl; exact ha hj)]; exact hyj
      · rw [Finset.sum_insert ha]; beta_reduce
        rw [ite_eq_left rfl, zero_smul, zero_add, ← hysum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (by rintro rfl; exact ha hi)]
    set α := N a ⬝ᵥ x₀ with hα
    rcases lt_trichotomy α 0 with hneg | hzero | hpos
    · -- eliminate the new row: rows `M i = (N i ⬝ᵥ x₀) • N a - α • N i`
      rcases ih (fun i => (N i ⬝ᵥ x₀) • N a - α • N i) with
        ⟨x₁, hx₁⟩ | ⟨z, hz0, ⟨j, hj, hzj⟩, hzsum⟩
      · obtain ⟨δ, hδ, hδs⟩ := wt_exists_small_pos s
          (fun i => ((N i ⬝ᵥ x₀) • N a - α • N i) ⬝ᵥ x₁) (fun i => -(N i ⬝ᵥ x₀)) hx₁
        left
        refine ⟨(-α) • x₁ + (N a ⬝ᵥ x₁ - δ) • x₀, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hα]
          nlinarith
        · have := hδs i hi
          simp only [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
            smul_eq_mul] at this ⊢
          linarith
      · right
        refine ⟨fun i => if i = a then (∑ i ∈ s, z i * (N i ⬝ᵥ x₀)) / (-α) else z i, ?_,
          ⟨j, Finset.mem_insert_of_mem hj, ?_⟩, ?_⟩
        · intro i hi
          by_cases hia : i = a
          · simp only [ite_eq_left hia]
            exact div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hz0 i hi) (hx₀ i hi).le)
              (by linarith)
          · simp only [ite_eq_right hia]
            exact hz0 i ((Finset.mem_insert.1 hi).resolve_left hia)
        · simp only [ite_eq_right (show j ≠ a by rintro rfl; exact ha hj)]; exact hzj
        · rw [Finset.sum_insert ha]; beta_reduce
          rw [ite_eq_left rfl]
          have hs : ∑ i ∈ s, (if i = a then (∑ i ∈ s, z i * (N i ⬝ᵥ x₀)) / (-α) else z i) • N i =
              ∑ i ∈ s, z i • N i :=
            Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (by rintro rfl; exact ha hi)]
          rw [hs]
          funext k
          have hk := congrFun hzsum k
          simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib, Pi.zero_apply, Pi.add_apply] at hk ⊢
          set A := ∑ i ∈ s, z i * (N i ⬝ᵥ x₀)
          set B := ∑ i ∈ s, z i * N i k
          have hk' : A * N a k - α * B = 0 := by
            rw [← hk, Finset.sum_mul, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)
          have hα0 : α ≠ 0 := hneg.ne
          field_simp
          linarith
    · -- the new row is orthogonal to `x₀`
      by_cases ha0 : N a = 0
      · right
        refine ⟨fun i => if i = a then 1 else 0, ?_, ⟨a, Finset.mem_insert_self a s, by simp⟩, ?_⟩
        · intro i _
          by_cases hia : i = a <;> simp [hia]
        · rw [Finset.sum_insert ha]; beta_reduce
          rw [ite_eq_left rfl, one_smul, ha0, zero_add]
          exact Finset.sum_eq_zero fun i hi => by
            rw [ite_eq_right (by rintro rfl; exact ha hi), zero_smul]
      · obtain ⟨δ, hδ, hδs⟩ := wt_exists_small_pos s (fun i => N i ⬝ᵥ x₀)
          (fun i => N i ⬝ᵥ N a) hx₀
        left
        refine ⟨x₀ + δ • N a, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have hself : 0 < N i ⬝ᵥ N i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
              (Ne.symm (mt dotProduct_self_eq_zero.1 ha0))
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ← hα, hzero, zero_add]
          positivity
        · simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using hδs i hi
    · left
      refine ⟨x₀, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hpos
      · exact hx₀ i hi

end CycleProductsFactorComplexityAffineWalks
