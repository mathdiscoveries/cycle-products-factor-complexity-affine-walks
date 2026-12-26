/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Heights
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tools for Section 9: the ultrafilter, limits, and the Subspace Theorem along it

Section 9 of the written proof repeatedly passes to infinite subsets of the index set (the
extraction (E1)–(E4) of Section 9.1, the auxiliary index sets in Lemmas 9.3 and 9.5, the stable
rank of Lemma 9.7, and the final "one subspace contains `z(i)` for infinitely many `i`"). We
replace all of these by one nonprincipal ultrafilter `𝓤` on `ℕ` (the hyperfilter): every
property of an index either holds `𝓤`-almost always or fails `𝓤`-almost always, bounded real
sequences converge along `𝓤`, and a finite union of sets is `𝓤`-large only if one of them is.
Since `𝓤` refines `atTop`, every statement "for all large `i`" of Definition 8.1 holds
`𝓤`-almost always. This file collects these facts and the form of Corollary 3.4 used twice in
Section 9 (in Lemma 9.5 and at the end of the proof).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset Topology

/-- The nonprincipal ultrafilter on `ℕ` along which all of Section 9 is run; it replaces the
successive infinite index sets of the written proof. -/
noncomputable def nsU : Ultrafilter ℕ := hyperfilter ℕ

/-- The ultrafilter `𝓤`, as a filter. -/
scoped notation "𝓤" => (Ns.nsU : Filter ℕ)

/-- `𝓤` refines `atTop`: every condition of Definition 8.1 that holds for large `i` holds
`𝓤`-almost always. -/
theorem nsU_le_atTop : 𝓤 ≤ atTop := Nat.hyperfilter_le_atTop

/-- Conditions holding for all large indices hold `𝓤`-almost always. -/
theorem ev_of_atTop {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) : ∀ᶠ i in 𝓤, p i :=
  nsU_le_atTop h

/-- A finite union is `𝓤`-large only if one member is: if for `𝓤`-almost every `i` some
`x ∈ s` has `P x i`, then a single `x ∈ s` has `P x i` for `𝓤`-almost every `i`. This replaces
"one of finitely many alternatives occurs for infinitely many `i`" in Section 9. -/
theorem exists_mem_eventually {α : Type*} {s : Finset α} {P : α → ℕ → Prop}
    (h : ∀ᶠ i in 𝓤, ∃ x ∈ s, P x i) : ∃ x ∈ s, ∀ᶠ i in 𝓤, P x i := by
  by_contra hne
  push Not at hne
  have h2 : ∀ᶠ i in 𝓤, ∀ x ∈ s, ¬ P x i :=
    (eventually_all_finset s).2 fun x hx => hne x hx
  obtain ⟨i, hi, hi2⟩ := (h.and h2).exists
  obtain ⟨x, hx, hPx⟩ := hi
  exact hi2 x hx hPx

/-- Bounded real sequences converge along `𝓤` (compactness of `[-C, C]`); this replaces the
extraction of convergent subsequences in (E2), (E3) and Lemma 9.2(c). -/
theorem exists_tendsto_of_bdd {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in 𝓤, |f i| ≤ C) :
    ∃ a, Tendsto f 𝓤 (𝓝 a) := by
  have hmem : ↑(Ultrafilter.map f nsU) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact h.mono fun i hi => abs_le.1 hi
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
  exact ⟨a, by rw [Ultrafilter.coe_map] at ha; exact ha⟩

/-- A sum of finitely many terms that is `𝓤`-almost always nonzero is dominated by a single
term: some `x₀` has `|∑ f x i| ≤ |s| |f x₀ i|` for `𝓤`-almost every `i`. Used in Lemma 9.5(a)
(upper bound for the rate of a monomial sum) and in Lemma 9.9(b) (choice of `b_*`). -/
theorem exists_dom_term {α : Type*} (s : Finset α) (f : α → ℕ → ℚ)
    (h : ∀ᶠ i in 𝓤, ∑ x ∈ s, f x i ≠ 0) :
    ∃ x₀ ∈ s, ∀ᶠ i in 𝓤, |∑ x ∈ s, f x i| ≤ (s.card : ℚ) * |f x₀ i| := by
  apply exists_mem_eventually
  refine h.mono fun i hi => ?_
  have hs : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp [hs] at hi
  obtain ⟨x₀, hx₀, hmax⟩ := s.exists_max_image (fun x => |f x i|) hs
  refine ⟨x₀, hx₀, ?_⟩
  calc |∑ x ∈ s, f x i| ≤ ∑ x ∈ s, |f x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ s, |f x₀ i| := Finset.sum_le_sum hmax
    _ = (s.card : ℚ) * |f x₀ i| := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A proper subspace of `ℚ^κ` lies in the kernel of a nonzero linear form: there are rationals
`a_x`, not all zero, with `∑ a_x z_x = 0` on it. This is how "contained in a proper subspace"
is used after Corollary 3.4 in Lemma 9.5 and at the end of Section 9. -/
theorem exists_rel_of_ne_top {κ : Type*} [Fintype κ] {U : Submodule ℚ (κ → ℚ)} (hU : U ≠ ⊤) :
    ∃ a : κ → ℚ, a ≠ 0 ∧ ∀ z ∈ U, ∑ x, a x * z x = 0 := by
  classical
  obtain ⟨f, hf0, hfU⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hU)
  refine ⟨fun x => f fun j => if x = j then 1 else 0, ?_, fun z hz => ?_⟩
  · intro ha
    apply hf0
    refine LinearMap.ext fun z => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f z]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have := congrFun ha x
    simp only [Pi.zero_apply] at this
    rw [this, smul_zero]
  · have h1 : f z = 0 := hfU hz
    rw [LinearMap.pi_apply_eq_sum_univ f z] at h1
    simpa [smul_eq_mul, mul_comm] using h1

/-- Corollary 3.4 (in the form `subspace_sint`) along the ultrafilter, for a finite index type of
variables with at least two elements and forms as in `subspace_sint`: if `𝓤`-almost every `z(i)`
is a nonzero vector of `S`-integers satisfying the product bound with right side
`(∏_x H(z_x(i)))^{-ε}`, then a single nonzero linear relation `∑ a_x z_x(i) = 0` with rational
coefficients holds for `𝓤`-almost every `i`. -/
theorem subspace_U (hST : SchlickeweiSubspace) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {κ : Type*} [Fintype κ] (hκ : 2 ≤ Fintype.card κ)
    (L₀ : κ → κ → ℚ) (L : ℕ → κ → κ → ℚ) (h₀ : LinearIndependent ℚ L₀)
    (hL : ∀ p ∈ S, LinearIndependent ℚ (L p)) {ε : ℝ} (hε : 0 < ε) (z : ℕ → κ → ℚ)
    (hz : ∀ᶠ i in 𝓤, z i ≠ 0 ∧ (∀ x, IsSInt S (z i x)) ∧
      (∏ x, |((∑ y, L₀ x y * z i y : ℚ) : ℝ)|) *
          ∏ p ∈ S, ∏ x, ((padicNorm p (∑ y, L p x y * z i y) : ℚ) : ℝ) ≤
        (∏ x, (height (z i x) : ℝ)) ^ (-ε)) :
    ∃ a : κ → ℚ, a ≠ 0 ∧ ∀ᶠ i in 𝓤, ∑ x, a x * z i x = 0 := by
  classical
  set e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let Φ : (κ → ℚ) →ₗ[ℚ] (Fin (Fintype.card κ) → ℚ) := LinearMap.funLeft ℚ ℚ e.symm
  have hΦ : LinearMap.ker Φ = ⊥ :=
    LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective)
  have hli : ∀ M : κ → κ → ℚ, LinearIndependent ℚ M →
      LinearIndependent ℚ (fun a b => M (e.symm a) (e.symm b)) := by
    intro M hM
    have := (hM.comp e.symm e.symm.injective).map' Φ hΦ
    exact this
  obtain ⟨T, hT, hTz⟩ := subspace_sint hST hS hκ (fun a b => L₀ (e.symm a) (e.symm b))
    (fun p a b => L p (e.symm a) (e.symm b)) (hli L₀ h₀) (fun p hp => hli (L p) (hL p hp)) hε
  have hev : ∀ᶠ i in 𝓤, ∃ U ∈ T, (fun b => z i (e.symm b)) ∈ U := by
    refine hz.mono fun i ⟨hz0, hzS, hzine⟩ => hTz _ ?_ (fun b => hzS _) ?_
    · intro h0
      apply hz0
      funext x
      have := congrFun h0 (e x)
      simpa using this
    · have h1 : ∀ a : Fin (Fintype.card κ), ∀ M : κ → κ → ℚ,
          ∑ b, M (e.symm a) (e.symm b) * z i (e.symm b) = ∑ y, M (e.symm a) y * z i y :=
        fun a M => Equiv.sum_comp e.symm (fun y => M (e.symm a) y * z i y)
      simp only [h1]
      rw [Equiv.prod_comp e.symm (fun x => |((∑ y, L₀ x y * z i y : ℚ) : ℝ)|),
        Equiv.prod_comp e.symm (fun x => (height (z i x) : ℝ))]
      simp only [fun p => Equiv.prod_comp e.symm
        (fun x => ((padicNorm p (∑ y, L p x y * z i y) : ℚ) : ℝ))]
      exact hzine
  obtain ⟨U, hUT, hU⟩ := exists_mem_eventually hev
  obtain ⟨a, ha0, ha⟩ := exists_rel_of_ne_top (hT U hUT)
  refine ⟨fun x => a (e x), ?_, hU.mono fun i hi => ?_⟩
  · intro h
    apply ha0
    funext b
    have := congrFun h (e.symm b)
    simpa using this
  · have := ha _ hi
    rw [← Equiv.sum_comp e.symm (fun x => a (e x) * z i x)] at *
    simpa using this

/-- The coordinate forms `X_x` are linearly independent; they are the forms chosen at most
places in Lemma 9.5 and in Section 9.7. -/
theorem li_coord (κ : Type*) [Fintype κ] [DecidableEq κ] :
    LinearIndependent ℚ (fun x y : κ => if x = y then (1 : ℚ) else 0) := by
  rw [Fintype.linearIndependent_iff]
  intro ω h x
  have := congrFun h x
  simpa [Finset.sum_apply] using this

/-- The coordinate forms with the form `X_{x₀}` replaced by `∑_y c_y X_y`, `c_{x₀} ≠ 0`, are
linearly independent: the forms chosen at `∞` in the proof of Lemma 9.5. -/
theorem li_special {κ : Type*} [Fintype κ] [DecidableEq κ] (x₀ : κ) (c : κ → ℚ)
    (hc : c x₀ ≠ 0) :
    LinearIndependent ℚ (fun x y : κ => if x = x₀ then c y else if x = y then (1 : ℚ) else 0) := by
  rw [Fintype.linearIndependent_iff]
  intro ω h
  have hcol : ∀ y, ω x₀ * c y + (if y = x₀ then 0 else ω y) = 0 := by
    intro y
    have := congrFun h y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_eq_add_sum_compl x₀] at this
    simp only [↓reduceIte] at this
    refine Eq.trans ?_ this
    congr 1
    rw [Finset.sum_congr rfl (g := fun x => if x = y then ω x else 0)]
    · rw [Finset.sum_ite_eq']
      by_cases hy : y = x₀ <;> simp [hy]
    · intro x hx
      rw [Finset.mem_compl, Finset.mem_singleton] at hx
      simp [hx]
  have h0 : ω x₀ = 0 := by
    have := hcol x₀
    simp only [↓reduceIte, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hc
  intro y
  by_cases hy : y = x₀
  · rw [hy, h0]
  · have := hcol y
    simpa [h0, hy] using this

/-- Regrouping the product in (3.2) variable by variable: the product over all places and all
forms equals the product over the forms' indices of the local products. Used in the proofs of
Lemmas 9.5 and 9.11. -/
theorem prod_places {κ : Type*} [Fintype κ] (S : Finset ℕ) (A : κ → ℝ) (B : ℕ → κ → ℝ) :
    (∏ x, A x) * ∏ q ∈ S, ∏ x, B q x = ∏ x, (A x * ∏ q ∈ S, B q x) := by
  rw [Finset.prod_comm (s := S), ← Finset.prod_mul_distrib]

end Ns

end CycleProductsFactorComplexityAffineWalks
