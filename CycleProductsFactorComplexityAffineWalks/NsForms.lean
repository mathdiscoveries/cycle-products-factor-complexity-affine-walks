/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsLaurent

/-!
# The linear forms at `p` (Section 9.7, Lemma 9.10)

The variables are `X_{b,e}` for `b ∈ Fin r` and `e` in the box `ℬ`, indexed by `Fin r × ℬ`. The
forms at the chosen prime `p` are the coordinate forms `X_{b,e}` for `(b, e) ∉ 𝒯` and, for
`(b_*, s + e_*) ∈ 𝒯`, the form `𝓛_s = ∑_b ∑_e q_{b,e} X_{b,s+e}` (`formP`). Lemma 9.10 is
`li_formP`; the order on classes used in its proof is "first `f₁`, then `f₂`" for two additive
functionals with `e_*` greatest among the exponents of `q_{b_*}`, which is the only property of
`⪯` the written proof uses.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Finset

variable {r d : ℕ}

/-- The forms chosen at `p` (Section 9.7): row `x = (b, e)` is `𝓛_{e - e_*}` when `b = b_*` and
`e - e_* ∈ Σ`, and the coordinate form `X_x` otherwise. -/
def formP (B Sh : Finset (Fin d → ℤ)) (q : Fin r → (Fin d → ℤ) →₀ ℚ) (bs : Fin r)
    (es : Fin d → ℤ) (x y : Fin r × B) : ℚ :=
  if x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh then
    q y.1 ((y.2 : Fin d → ℤ) - ((x.2 : Fin d → ℤ) - es))
  else if x = y then 1 else 0

/-- Lemma 9.10 (independence of the forms at `p`). If `q_{b_*, e_*} ≠ 0` and every other
exponent `v` of `q_{b_*}` is below `e_*` for the order "first `f₁`, then `f₂`" (two additive
functionals), the forms `formP` are linearly independent. If some form `𝓛_s` had a nonzero
coefficient in a vanishing combination, take the greatest such `s'`: the coefficient of the
variable `X_{b_*, s' + e_*}` in the combination is the coefficient of `𝓛_{s'}` times
`q_{b_*,e_*}`, which is not zero. -/
theorem li_formP (B Sh : Finset (Fin d → ℤ)) (q : Fin r → (Fin d → ℤ) →₀ ℚ) (bs : Fin r)
    (es : Fin d → ℤ) (f₁ f₂ : (Fin d → ℤ) →+ ℝ) (hq0 : q bs es ≠ 0)
    (hq : ∀ v ∈ (q bs).support, v ≠ es → f₁ v < f₁ es ∨ (f₁ v = f₁ es ∧ f₂ v < f₂ es)) :
    LinearIndependent ℚ (formP B Sh q bs es) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro ω hω
  have hcol : ∀ y, ∑ x, ω x * formP B Sh q bs es x y = 0 := fun y => by
    have := congrFun hω y
    simpa [Finset.sum_apply] using this
  set T : Finset (Fin r × B) :=
    Finset.univ.filter (fun x => x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh) with hTdef
  have hmemT : ∀ x, x ∈ T ↔ (x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh) := fun x => by
    simp [hTdef]
  have hT : ∀ x ∈ T, ω x = 0 := by
    by_contra hne
    push Not at hne
    set W := T.filter (fun x => ω x ≠ 0) with hWdef
    have hW : W.Nonempty := by
      obtain ⟨x, hx, hx'⟩ := hne
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩
    obtain ⟨x₁, hx₁, hmax₁⟩ := W.exists_max_image (fun x => f₁ (x.2 : Fin d → ℤ)) hW
    set W' := W.filter (fun x => f₁ (x.2 : Fin d → ℤ) = f₁ (x₁.2 : Fin d → ℤ)) with hW'def
    have hW' : W'.Nonempty := ⟨x₁, Finset.mem_filter.2 ⟨hx₁, rfl⟩⟩
    obtain ⟨x', hx', hmax₂⟩ := W'.exists_max_image (fun x => f₂ (x.2 : Fin d → ℤ)) hW'
    obtain ⟨hx'W, hx'f⟩ := Finset.mem_filter.1 hx'
    obtain ⟨hx'T, hx'ω⟩ := Finset.mem_filter.1 hx'W
    obtain ⟨hx'b, hx'S⟩ := (hmemT x').1 hx'T
    have key : ∀ x, x ≠ x' → ω x * formP B Sh q bs es x x' = 0 := by
      intro x hxx'
      by_cases hxT : x ∈ T
      · by_cases hωx : ω x = 0
        · rw [hωx, zero_mul]
        · have hxW : x ∈ W := Finset.mem_filter.2 ⟨hxT, hωx⟩
          obtain ⟨hxb, hxS⟩ := (hmemT x).1 hxT
          have h1 : f₁ (x.2 : Fin d → ℤ) ≤ f₁ (x'.2 : Fin d → ℤ) :=
            (hmax₁ x hxW).trans_eq hx'f.symm
          have h2 : f₁ (x.2 : Fin d → ℤ) = f₁ (x'.2 : Fin d → ℤ) →
              f₂ (x.2 : Fin d → ℤ) ≤ f₂ (x'.2 : Fin d → ℤ) := fun h =>
            hmax₂ x (Finset.mem_filter.2 ⟨hxW, h.trans hx'f⟩)
          have hne2 : (x.2 : Fin d → ℤ) ≠ x'.2 := fun h =>
            hxx' (Prod.ext (hxb.trans hx'b.symm) (Subtype.ext h))
          set v := (x'.2 : Fin d → ℤ) - ((x.2 : Fin d → ℤ) - es) with hv
          have hvne : v ≠ es := by
            intro h
            apply hne2
            have : (x'.2 : Fin d → ℤ) - x.2 = v - es := by rw [hv]; abel
            rw [h, sub_self, sub_eq_zero] at this
            exact this.symm
          have e1 : f₁ v = f₁ x'.2 - f₁ x.2 + f₁ es := by rw [hv, map_sub, map_sub]; ring
          have e2 : f₂ v = f₂ x'.2 - f₂ x.2 + f₂ es := by rw [hv, map_sub, map_sub]; ring
          have hqv : q bs v = 0 := by
            by_contra hqv
            rcases hq v (Finsupp.mem_support_iff.2 hqv) hvne with h | ⟨h, h'⟩
            · linarith
            · have := h2 (by linarith)
              linarith
          rw [formP, ite_eq_left ⟨hxb, hxS⟩, hx'b, ← hv, hqv, mul_zero]
      · rw [formP, ite_eq_right (fun h => hxT ((hmemT x).2 h)), ite_eq_right hxx', mul_zero]
    have := hcol x'
    rw [Finset.sum_eq_single x' (fun x _ h => key x h) (by simp)] at this
    rw [formP, ite_eq_left ⟨hx'b, hx'S⟩, hx'b, sub_sub_cancel] at this
    exact mul_ne_zero hx'ω hq0 this
  intro x
  by_cases hxT : x ∈ T
  · exact hT x hxT
  · have := hcol x
    rw [Finset.sum_eq_single x (fun y _ hyx => ?_) (by simp)] at this
    · rw [formP, ite_eq_right (fun h => hxT ((hmemT x).2 h)), ite_eq_left rfl, mul_one] at this
      exact this
    · by_cases hyT : y ∈ T
      · rw [hT y hyT, zero_mul]
      · rw [formP, ite_eq_right (fun h => hyT ((hmemT y).2 h)), ite_eq_right hyx, mul_zero]

/-- The value of a coordinate row of `formP`. -/
theorem formP_apply_coord (B Sh : Finset (Fin d → ℤ)) (q : Fin r → (Fin d → ℤ) →₀ ℚ)
    (bs : Fin r) (es : Fin d → ℤ) (x : Fin r × B)
    (hx : ¬ (x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh)) (z : Fin r × B → ℚ) :
    ∑ y, formP B Sh q bs es x y * z y = z x := by
  classical
  rw [Finset.sum_eq_single x (fun y _ hyx => by
    rw [formP, ite_eq_right hx, ite_eq_right (Ne.symm hyx), zero_mul]) (by simp)]
  rw [formP, ite_eq_right hx, ite_eq_left rfl, one_mul]

/-- The value of a row `𝓛_s` of `formP` (the first equality of (9.10)), when `s + e ∈ ℬ` for
every exponent `e` of `q`. -/
theorem formP_apply_L (B Sh : Finset (Fin d → ℤ)) (q : Fin r → (Fin d → ℤ) →₀ ℚ)
    (bs : Fin r) (es : Fin d → ℤ) (x : Fin r × B)
    (hx : x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh) (F : Fin r → (Fin d → ℤ) → ℚ)
    (hB : ∀ b, ∀ v ∈ (q b).support, ((x.2 : Fin d → ℤ) - es) + v ∈ B) :
    ∑ y, formP B Sh q bs es x y * F y.1 y.2 =
      ∑ b, ∑ v ∈ (q b).support, q b v * F b (((x.2 : Fin d → ℤ) - es) + v) := by
  classical
  simp only [formP, ite_eq_left hx]
  set s := (x.2 : Fin d → ℤ) - es
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_coe_sort B (fun e => q b (e - s) * F b e)]
  rw [← Finset.sum_map (q b).support (addLeftEmbedding s) (fun e => q b (e - s) * F b e) |>.trans
    (Finset.sum_congr rfl fun v _ => by simp)]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro e he
    rw [Finset.mem_map] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact hB b v hv
  · intro e _ he
    have : e - s ∉ (q b).support := by
      intro h
      apply he
      rw [Finset.mem_map]
      exact ⟨e - s, h, by simp⟩
    rw [Finsupp.notMem_support_iff.1 this, zero_mul]

end Ns

end CycleProductsFactorComplexityAffineWalks
