/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsLead
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

/-!
# Laurent data and the box (Section 9.7, first part)

* `exists_lattice`: for a finite set of exponents, the subgroup of `Γ = (ℕ →₀ ℤ)/Kc` generated
  by their classes is finitely generated and torsion-free (Lemma 9.2(b)), hence free; lifting a
  basis gives exponents `ĝ_1, …, ĝ_𝖽` such that `e ↦ γ^e = ∏_ν γ_ν^{e_ν}` is injective on classes
  and every given exponent has the class of some `γ^e`.
* `conv`: rewriting an element of `ℛ` in the monomials `γ^e`, as in (9.8).
* `exists_sep`: an additive functional on `ℤ^𝖽` with a unique maximizer on a given nonempty finite
  set. It replaces the order `⪯` of Lemma 9.6 for breaking ties between classes of equal real rate:
  Lemma 9.10 is proved for the order "first `ρ`, then this functional", which is compatible with
  addition, and this is all its proof uses.
* `box_count`: boxes with `|ℬ| ≤ 2|Σ|`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset

variable {S : Finset ℕ} {sys : System S}

/-- The exponent of `γ^e = ∏_ν γ_ν^{e_ν}` (Section 9.7). -/
noncomputable def γexp {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (e : Fin d → ℤ) : ℕ →₀ ℤ := ∑ ν, e ν • ĝ ν

/-- The exponent of `γ^{e + e'}` is the sum of exponents. -/
theorem γexp_add {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (e e' : Fin d → ℤ) :
    γexp ĝ (e + e') = γexp ĝ e + γexp ĝ e' := by
  simp [γexp, add_smul, Finset.sum_add_distrib]

/-- The exponent of `γ^{e - e'}` is the difference of exponents. -/
theorem γexp_sub {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (e e' : Fin d → ℤ) :
    γexp ĝ (e - e') = γexp ĝ e - γexp ĝ e' := by
  simp [γexp, sub_smul, Finset.sum_sub_distrib]

/-- The class group `Γ` of Section 9.2, as a quotient of the exponents. -/
abbrev Γc (sys : System S) := (ℕ →₀ ℤ) ⧸ Kc sys

/-- Lemma 9.2(b): `Γ` is torsion-free. -/
theorem Γc_torsionFree : Module.IsTorsionFree ℤ (Γc sys) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun n x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H g =>
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hx
      rw [QuotientAddGroup.eq_zero_iff]
      exact zsmul_mem_Kc hn hx

/-- Section 9.7, the Laurent data: for a finite set `G₀` of exponents there are `𝖽` and
exponents `ĝ_ν` such that distinct `e` give distinct classes `[γ^e]`, and every `g ∈ G₀` has the
class of some `γ^e`. (`Γ_N` is finitely generated and torsion-free, hence free.) -/
theorem exists_lattice (G₀ : Finset (ℕ →₀ ℤ)) :
    ∃ (d : ℕ) (ĝ : Fin d → ℕ →₀ ℤ), (∀ e e' : Fin d → ℤ, γexp ĝ e - γexp ĝ e' ∈ Kc sys → e = e') ∧
      ∀ g ∈ G₀, ∃ e : Fin d → ℤ, g - γexp ĝ e ∈ Kc sys := by
  classical
  have := Γc_torsionFree (sys := sys)
  set W : Submodule ℤ (Γc sys) :=
    Submodule.span ℤ ((G₀.image (QuotientAddGroup.mk : (ℕ →₀ ℤ) → Γc sys)) : Set (Γc sys))
  have hfin : Module.Finite ℤ W := by
    rw [Module.Finite.iff_fg]
    exact Submodule.fg_span (Finset.finite_toSet _)
  have htf : Module.IsTorsionFree ℤ W :=
    Function.Injective.moduleIsTorsionFree _ Subtype.val_injective fun _ _ => rfl
  obtain ⟨d, bas⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := W)
  let ĝ : Fin d → ℕ →₀ ℤ := fun ν => ((bas ν : W) : Γc sys).out
  have hmk : ∀ e : Fin d → ℤ, (QuotientAddGroup.mk (γexp ĝ e) : Γc sys) =
      ((∑ ν, e ν • bas ν : W) : Γc sys) := by
    intro e
    simp only [γexp, Submodule.coe_sum, Submodule.coe_smul, ĝ]
    rw [← QuotientAddGroup.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq']
  refine ⟨d, ĝ, fun e e' h => ?_, fun g hg => ?_⟩
  · have h1 : (QuotientAddGroup.mk (γexp ĝ e) : Γc sys) = QuotientAddGroup.mk (γexp ĝ e') := by
      rw [QuotientAddGroup.eq]
      have := (Kc sys).neg_mem h
      rwa [neg_sub, sub_eq_neg_add] at this
    rw [hmk, hmk] at h1
    have h2 := Subtype.ext h1
    have h3 : ∑ ν, (e ν - e' ν) • bas ν = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]
    funext ν
    have := (Fintype.linearIndependent_iff.1 bas.linearIndependent) _ h3 ν
    exact sub_eq_zero.1 this
  · have hmem : (QuotientAddGroup.mk g : Γc sys) ∈ W :=
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))
    refine ⟨fun ν => bas.repr ⟨_, hmem⟩ ν, ?_⟩
    have h1 : (QuotientAddGroup.mk (γexp ĝ (fun ν => bas.repr ⟨_, hmem⟩ ν)) : Γc sys) =
        QuotientAddGroup.mk g := by
      rw [hmk]
      have := bas.sum_repr ⟨_, hmem⟩
      exact congrArg Subtype.val this
    rw [QuotientAddGroup.eq] at h1
    rwa [neg_add_eq_sub] at h1

/-! ### Rewriting in the monomials `γ^e` -/

variable (sys) in
/-- The value `∑_e Q_e γ^e(i)` of a coefficient family on `ℤ^𝖽`. -/
noncomputable def evE {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (Q : (Fin d → ℤ) →₀ ℚ) : ℕ → ℚ :=
  Finsupp.linearCombination ℚ (fun v i => mon sys (γexp ĝ v) i) Q

/-- Unfolding `evE` as a finite sum. -/
theorem evE_apply {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (Q : (Fin d → ℤ) →₀ ℚ) (i : ℕ) :
    evE sys ĝ Q i = ∑ v ∈ Q.support, Q v * mon sys (γexp ĝ v) i := by
  rw [evE, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

/-- (9.8): the coefficients of `J` in the monomials `γ^e`, given for each exponent `g` of `J` an
`e = eOf g` and a constant `u = uOf g` with `∏ M^g = u γ^e`. -/
noncomputable def conv {d : ℕ} (eOf : (ℕ →₀ ℤ) → Fin d → ℤ) (uOf : (ℕ →₀ ℤ) → ℚ) (J : Fm) :
    (Fin d → ℤ) →₀ ℚ :=
  ∑ g ∈ J.support, Finsupp.single (eOf g) (J g * uOf g)

/-- (9.8): rewriting `J` in the monomials `γ^e` does not change its value `𝓤`-almost always. -/
theorem evE_conv {d : ℕ} (ĝ : Fin d → ℕ →₀ ℤ) (eOf : (ℕ →₀ ℤ) → Fin d → ℤ)
    (uOf : (ℕ →₀ ℤ) → ℚ) (J : Fm)
    (h : ∀ g ∈ J.support, ∀ᶠ i in 𝓤, mon sys g i = uOf g * mon sys (γexp ĝ (eOf g)) i) :
    ∀ᶠ i in 𝓤, evE sys ĝ (conv eOf uOf J) i = evF sys J i := by
  refine ((eventually_all_finset _).2 h).mono fun i hi => ?_
  rw [evF_apply, conv, evE, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, hi g hg]
  ring

/-- The coefficient of `γ^v` in `conv`: the sum of the terms of `J` with `eOf g = v`. -/
theorem conv_apply {d : ℕ} (eOf : (ℕ →₀ ℤ) → Fin d → ℤ) (uOf : (ℕ →₀ ℤ) → ℚ) (J : Fm)
    (v : Fin d → ℤ) :
    conv eOf uOf J v = ∑ g ∈ J.support.filter (fun g => eOf g = v), J g * uOf g := by
  classical
  rw [conv, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.single_apply]

/-- The exponents of `conv` are among the `eOf g` with `g` an exponent of `J`. -/
theorem support_conv {d : ℕ} (eOf : (ℕ →₀ ℤ) → Fin d → ℤ) (uOf : (ℕ →₀ ℤ) → ℚ) (J : Fm) :
    (conv eOf uOf J).support ⊆ J.support.image eOf := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, conv_apply] at hv
  obtain ⟨g, hg, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [Finset.mem_filter] at hg
  exact Finset.mem_image.2 ⟨g, hg.1, hg.2⟩

/-! ### A separating functional -/

/-- The polynomial `∑_ν v_ν X^ν`. -/
noncomputable def polOf {d : ℕ} (v : Fin d → ℤ) : Polynomial ℝ :=
  ∑ ν, Polynomial.C ((v ν : ℤ) : ℝ) * Polynomial.X ^ (ν : ℕ)

/-- The polynomial of a nonzero vector is nonzero (needed in `exists_sep`). -/
theorem polOf_ne_zero {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) : polOf v ≠ 0 := by
  classical
  obtain ⟨ν, hν⟩ : ∃ ν, v ν ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  intro h0
  have := congrArg (fun p => Polynomial.coeff p (ν : ℕ)) h0
  simp only [polOf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single ν (fun ν' _ h => by simp [Fin.val_ne_of_ne (Ne.symm h)])
    (by simp)] at this
  simp only [↓reduceIte, Int.cast_eq_zero] at this
  exact hν this

/-- A functional `ℓ : ℤ^𝖽 → ℝ`, additive, with a unique maximizer `e₀` on the nonempty finite set
`E`: take `ℓ(e) = ∑_ν e_ν θ^ν` for `θ` avoiding the roots of the finitely many polynomials
`∑_ν (e - e')_ν X^ν`. -/
theorem exists_sep {d : ℕ} (E : Finset (Fin d → ℤ)) (hE : E.Nonempty) :
    ∃ ℓ : (Fin d → ℤ) →+ ℝ, ∃ e₀ ∈ E, ∀ e ∈ E, e ≠ e₀ → ℓ e < ℓ e₀ := by
  classical
  set bad : Finset ℝ := ((E ×ˢ E).filter (fun p => p.1 ≠ p.2)).biUnion
    (fun p => (polOf (p.1 - p.2)).roots.toFinset)
  obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset bad
  let ℓ : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun e => ∑ ν, ((e ν : ℤ) : ℝ) * θ ^ (ν : ℕ)
      map_zero' := by simp
      map_add' := fun e e' => by simp [add_mul, Finset.sum_add_distrib] }
  have hinj : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ℓ e ≠ ℓ e' := by
    intro e he e' he' hne heq
    apply hθ
    rw [Finset.mem_biUnion]
    refine ⟨(e, e'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨he, he'⟩, hne⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (polOf_ne_zero (sub_ne_zero.2 hne))]
    simp only [Polynomial.IsRoot, polOf, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.sub_apply, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 heq
  obtain ⟨e₀, he₀, hmax⟩ := E.exists_max_image ℓ hE
  exact ⟨ℓ, e₀, he₀, fun e he hne => lt_of_le_of_ne (hmax e he) (hinj e he e₀ he₀ hne)⟩

/-! ### Boxes -/

/-- The box `{-t, …, t}^𝖽`. -/
def box (d t : ℕ) : Finset (Fin d → ℤ) := Finset.Icc (fun _ => -(t : ℤ)) (fun _ => (t : ℤ))

/-- Membership in the box: all coordinates have absolute value at most `t`. -/
theorem mem_box {d t : ℕ} {e : Fin d → ℤ} : e ∈ box d t ↔ ∀ ν, |e ν| ≤ t := by
  simp only [box, Finset.mem_Icc, Pi.le_def, abs_le]
  constructor
  · rintro ⟨h1, h2⟩ ν
    exact ⟨h1 ν, h2 ν⟩
  · intro h
    exact ⟨fun ν => (h ν).1, fun ν => (h ν).2⟩

/-- The box `{-t, …, t}^𝖽` has `(2t+1)^𝖽` points. -/
theorem card_box (d t : ℕ) : (box d t).card = (2 * t + 1) ^ d := by
  rw [box, Pi.card_Icc, Int.card_Icc]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The choice of `Θ` in Section 9.7: with `t = 2K𝖽 + 1`, the box of radius `t + K` has at most
twice as many points as the box of radius `t` (Bernoulli's inequality). -/
theorem box_count (K d : ℕ) :
    (2 * (2 * K * d + 1 + K) + 1) ^ d ≤ 2 * (2 * (2 * K * d + 1) + 1) ^ d := by
  set t := 2 * K * d + 1
  have hm : (0 : ℝ) < 2 * (t + K) + 1 := by positivity
  set a : ℝ := -(2 * K) / (2 * (t + K) + 1)
  have ha : -2 ≤ a := by
    rw [le_div_iff₀ hm]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    linarith
  have h1 : (1 : ℝ) + a = (2 * t + 1) / (2 * (t + K) + 1) := by
    rw [eq_div_iff hm.ne']
    simp only [a]
    field_simp
    ring
  have hb := one_add_mul_le_pow ha d
  rw [h1, div_pow] at hb
  have hmd : (0 : ℝ) < (2 * (t + K) + 1) ^ d := by positivity
  rw [le_div_iff₀ hmd] at hb
  have hda : (1 : ℝ) / 2 ≤ 1 + d * a := by
    have e1 : (d : ℝ) * a = -((2 * K * d) / (2 * (t + K) + 1)) := by
      simp only [a]
      ring
    have e2 : (2 * K * d : ℝ) / (2 * (t + K) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm]
      simp only [t]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) d]
    rw [e1]
    linarith
  have key : ((2 * (t + K) + 1 : ℕ) : ℝ) ^ d ≤ 2 * ((2 * t + 1 : ℕ) : ℝ) ^ d := by
    push_cast
    nlinarith
  exact_mod_cast key

end Ns

end CycleProductsFactorComplexityAffineWalks
