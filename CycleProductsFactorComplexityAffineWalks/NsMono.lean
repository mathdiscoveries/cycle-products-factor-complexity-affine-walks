/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsBasic
public import CycleProductsFactorComplexityAffineWalks.SystemDef
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Monomials and their independence (Section 9.2, Lemmas 9.2 and 9.3)

For a system over `S`, a monomial is `∏_j M_j^{g_j}` for a finitely supported integer sequence
`g : ℕ →₀ ℤ` (the constant factor `u ∈ U_S^+` of the written proof is absorbed into rational
coefficients later). To make `M_j(i)` a positive `S`-unit at every index we use the truncation
`Mt i j`, equal to `M_j(i)` for `j ≤ N_i` and to `1` otherwise; since `N_i → ∞`, this changes
nothing `𝓤`-almost always.

Instead of the group of germs `𝔐` modulo the constants `𝔘` we use the additive subgroup
`Kc ≤ ℕ →₀ ℤ` of exponents whose monomial is `𝓤`-almost always constant; two exponents have the same
class in `Γ` iff their difference lies in `Kc`. The ultrafilter replaces (E4) and Lemma 9.2(a) by a
dichotomy: a monomial equals a given value on a `𝓤`-large set of indices, or it differs from that
value on one. Lemma 9.2(b) is `zsmul_mem_Kc`. Lemma 9.3 is `indep`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset

variable {S : Finset ℕ} (sys : System S)

/-- The multiplier `M_j(i)`, replaced by `1` when `j > N_i` so that it is a positive `S`-unit at
every index (Section 9.2: "since `N_i → ∞`, each `M_j` is a germ"). -/
noncomputable def Mt (i j : ℕ) : ℚ := if j ≤ sys.N i then sys.M i j else 1

/-- The monomial `∏_j M_j^{g_j}` at the index `i` (Section 9.2), built from `Mt`. -/
noncomputable def mon (g : ℕ →₀ ℤ) (i : ℕ) : ℚ := g.prod fun j n => Mt sys i j ^ n


variable {sys}

/-- `Mt` is a positive `S`-unit, by the hypothesis `M_j ∈ U_S^+` of Definition 8.1. -/
theorem Mt_isSUnit (i j : ℕ) : IsSUnit S (Mt sys i j) := by
  unfold Mt
  split_ifs with h
  · exact sys.M_sunit i j h
  · exact isSUnit_one

/-- The truncated multipliers are positive. -/
theorem Mt_pos (i j : ℕ) : 0 < Mt sys i j := (Mt_isSUnit i j).pos

/-- `Mt` agrees with `M` in the range of Definition 8.1. -/
theorem Mt_eq {i j : ℕ} (h : j ≤ sys.N i) : Mt sys i j = sys.M i j := by
  simp [Mt, h]

/-- For fixed `j`, `Mt i j = M_j(i)` for `𝓤`-almost every `i`, since `N_i → ∞`. -/
theorem ev_Mt_eq (j : ℕ) : ∀ᶠ i in 𝓤, Mt sys i j = sys.M i j :=
  ev_of_atTop ((sys.tendsto_N.eventually_ge_atTop j).mono fun _ h => Mt_eq h)

/-- The monomial with exponent `0` is `1`. -/
theorem mon_zero (i : ℕ) : mon sys 0 i = 1 := by simp [mon]

/-- Monomials multiply by adding exponents. -/
theorem mon_add (g g' : ℕ →₀ ℤ) (i : ℕ) : mon sys (g + g') i = mon sys g i * mon sys g' i := by
  unfold mon
  exact Finsupp.prod_add_index' (fun j => zpow_zero _)
    (fun j a b => zpow_add₀ (Mt_pos i j).ne' a b)

/-- The monomial with exponent `n δ_j` is `M_j^n`. -/
theorem mon_single (j : ℕ) (n : ℤ) (i : ℕ) :
    mon sys (Finsupp.single j n) i = Mt sys i j ^ n := by
  unfold mon
  exact Finsupp.prod_single_index (zpow_zero _)

/-- Every monomial is a positive `S`-unit at every index. -/
theorem mon_isSUnit (g : ℕ →₀ ℤ) (i : ℕ) : IsSUnit S (mon sys g i) := by
  unfold mon Finsupp.prod
  exact IsSUnit.prod fun j _ => (Mt_isSUnit i j).zpow _

/-- Monomials are positive. -/
theorem mon_pos (g : ℕ →₀ ℤ) (i : ℕ) : 0 < mon sys g i := (mon_isSUnit g i).pos

/-- Monomials are nonzero. -/
theorem mon_ne_zero (g : ℕ →₀ ℤ) (i : ℕ) : mon sys g i ≠ 0 := (mon_pos g i).ne'

/-- The monomial of `-g` is the inverse of that of `g`. -/
theorem mon_neg (g : ℕ →₀ ℤ) (i : ℕ) : mon sys (-g) i = (mon sys g i)⁻¹ := by
  have h := mon_add (sys := sys) (-g) g i
  rw [neg_add_cancel, mon_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The monomial of `g - g'` is the quotient of monomials. -/
theorem mon_sub (g g' : ℕ →₀ ℤ) (i : ℕ) : mon sys (g - g') i = mon sys g i / mon sys g' i := by
  rw [sub_eq_add_neg, mon_add, mon_neg, div_eq_mul_inv]

/-- The monomial of `n • g` is the `n`-th power of that of `g`. -/
theorem mon_zsmul (n : ℤ) (g : ℕ →₀ ℤ) (i : ℕ) : mon sys (n • g) i = mon sys g i ^ n := by
  induction n using Int.induction_on with
  | zero => simp [mon_zero]
  | succ n ih =>
    rw [add_smul, one_smul, mon_add, ih, zpow_add_one₀ (mon_ne_zero g i)]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, mon_add, mon_neg, ih,
      zpow_sub_one₀ (mon_ne_zero g i)]

/-- The monomial of a sum of exponents is the product of monomials. -/
theorem mon_sum {α : Type*} (s : Finset α) (f : α → ℕ →₀ ℤ) (i : ℕ) :
    mon sys (∑ x ∈ s, f x) i = ∏ x ∈ s, mon sys (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mon_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mon_add, ih]

/-- Lemma 9.2(d), for `Mt`: `H(Mt i j) ≤ 2^{C'_j k_i}` (with `C'_j` replaced by
`max(C'_j, 0)`), by (S2). -/
theorem height_Mt (i j : ℕ) :
    (height (Mt sys i j) : ℝ) ≤ (2 : ℝ) ^ (max (sys.C' j) 0 * (sys.k i : ℝ)) := by
  unfold Mt
  split_ifs with h
  · refine (sys.S2M i j h).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · rw [show height (1 : ℚ) = 1 by simp [height], Nat.cast_one]
    exact Real.one_le_rpow (by norm_num)
      (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _))

/-- The exponent constant `C_μ` of Lemma 9.2(d) for the monomial with exponent `g`. -/
noncomputable def monC (sys : System S) (g : ℕ →₀ ℤ) : ℝ :=
  ∑ j ∈ g.support, ((g j).natAbs : ℝ) * max (sys.C' j) 0

/-- The constant `C_μ` is nonnegative. -/
theorem monC_nonneg (g : ℕ →₀ ℤ) : 0 ≤ monC sys g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

/-- Lemma 9.2(d): `H(μ(i)) ≤ 2^{C_μ k_i}` for every index. -/
theorem height_mon (g : ℕ →₀ ℤ) (i : ℕ) :
    (height (mon sys g i) : ℝ) ≤ (2 : ℝ) ^ (monC sys g * (sys.k i : ℝ)) := by
  unfold mon Finsupp.prod monC
  calc (height (∏ j ∈ g.support, Mt sys i j ^ g j) : ℝ)
      ≤ ∏ j ∈ g.support, (height (Mt sys i j ^ g j) : ℝ) := by
        exact_mod_cast height_prod_le _ _
    _ ≤ ∏ j ∈ g.support, (2 : ℝ) ^ (((g j).natAbs : ℝ) * max (sys.C' j) 0 * (sys.k i : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
        calc (height (Mt sys i j ^ g j) : ℝ) ≤ (height (Mt sys i j) : ℝ) ^ (g j).natAbs := by
              exact_mod_cast height_zpow_le _ _
          _ ≤ ((2 : ℝ) ^ (max (sys.C' j) 0 * (sys.k i : ℝ))) ^ (g j).natAbs :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (height_Mt i j) _
          _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              ring_nf
    _ = _ := by
        rw [← Real.rpow_sum_of_pos (by norm_num), Finset.sum_mul]


/-- The exponents of the constant monomials: `g ∈ Kc` iff `∏_j M_j^{g_j}` is `𝓤`-almost always
equal to one rational number. Two monomials have the same class in `Γ = 𝔐/𝔘` iff the difference
of their exponents lies in `Kc` (Section 9.2). -/
noncomputable def Kc (sys : System S) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {g | ∃ u : ℚ, ∀ᶠ i in 𝓤, mon sys g i = u}
  add_mem' := by
    rintro g g' ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u * u', (hu.and hu').mono fun i ⟨h1, h2⟩ => by rw [mon_add, h1, h2]⟩
  zero_mem' := ⟨1, Eventually.of_forall fun i => mon_zero i⟩
  neg_mem' := by
    rintro g ⟨u, hu⟩
    exact ⟨u⁻¹, hu.mono fun i h => by rw [mon_neg, h]⟩



/-- Membership in `K`: the monomial is `𝓤`-almost always a fixed constant. -/
theorem mem_Kc {g : ℕ →₀ ℤ} : g ∈ Kc sys ↔ ∃ u : ℚ, ∀ᶠ i in 𝓤, mon sys g i = u := Iff.rfl

/-- Lemma 9.2(b): if a power of a monomial with nonzero integer exponent is constant, so is the
monomial (a positive rational whose `n`-th power is fixed, `n ≠ 0`, is fixed). Hence `Γ` is
torsion-free. -/
theorem zsmul_mem_Kc {n : ℤ} (hn : n ≠ 0) {g : ℕ →₀ ℤ} (h : n • g ∈ Kc sys) : g ∈ Kc sys := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨i₀, hi₀⟩ := hu.exists
  refine ⟨mon sys g i₀, hu.mono fun i hi => ?_⟩
  rw [mon_zsmul] at hi hi₀
  exact (zpow_left_inj₀ (mon_pos g i).le (mon_pos g i₀).le hn).1 (hi.trans hi₀.symm)

/-- Lemma 9.3 (independence), along the ultrafilter, given `SUnitFiniteness`: for a nonempty finite
set `s`, if the exponents `g x` (`x ∈ s`) have pairwise distinct classes and the coefficients `c x`
are nonzero, then `∑_{x ∈ s} c x ∏_j M_j^{g x j}` is nonzero for `𝓤`-almost every index. The proof
is the written one: a minimal vanishing subsum, divided by one of its terms, gives a nondegenerate
solution of an `S`-unit equation; Theorem SU leaves finitely many values, one of which is taken
`𝓤`-almost always, so a ratio of two monomials is constant. -/
theorem indep (hSU : SUnitFiniteness) {α : Type*} (s : Finset α) (g : α → ℕ →₀ ℤ)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g x - g y ∉ Kc sys) (c : α → ℚ) (hc : ∀ x ∈ s, c x ≠ 0)
    (hs : s.Nonempty) : ∀ᶠ i in 𝓤, ∑ x ∈ s, c x * mon sys (g x) i ≠ 0 := by
  classical
  by_contra hne
  have hzero : ∀ᶠ i in 𝓤, ∑ x ∈ s, c x * mon sys (g x) i = 0 :=
    (Ultrafilter.eventually_not.2 hne).mono fun i hi => not_not.1 hi
  set 𝒮 := s.powerset.filter
    (fun I => I.Nonempty ∧ ∀ᶠ i in 𝓤, ∑ x ∈ I, c x * mon sys (g x) i = 0) with h𝒮
  have hs𝒮 : s ∈ 𝒮 := by
    rw [h𝒮, Finset.mem_filter]
    exact ⟨Finset.mem_powerset_self s, hs, hzero⟩
  obtain ⟨I, hI𝒮, hImin⟩ := 𝒮.exists_min_image Finset.card ⟨s, hs𝒮⟩
  rw [h𝒮, Finset.mem_filter, Finset.mem_powerset] at hI𝒮
  obtain ⟨hIs, hIne, hIev⟩ := hI𝒮
  -- proper nonempty subsums are `𝓤`-almost always nonzero
  have hproper : ∀ J ⊆ I, J ≠ I → J.Nonempty →
      ∀ᶠ i in 𝓤, ∑ x ∈ J, c x * mon sys (g x) i ≠ 0 := by
    intro J hJI hJne hJn
    refine Ultrafilter.eventually_not.2 fun hJ => ?_
    have hJ𝒮 : J ∈ 𝒮 := by
      rw [h𝒮, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.trans hIs, hJn, hJ⟩
    have := hImin J hJ𝒮
    exact absurd (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hJI, hJne⟩)) (not_lt.2 this)
  obtain ⟨x₀, hx₀⟩ := hIne
  set I₀ := I.erase x₀ with hI₀
  have hsplit : ∀ i, ∑ x ∈ I, c x * mon sys (g x) i =
      c x₀ * mon sys (g x₀) i + ∑ x ∈ I₀, c x * mon sys (g x) i := fun i =>
    (Finset.add_sum_erase I _ hx₀).symm
  have hterm : ∀ i, c x₀ * mon sys (g x₀) i ≠ 0 := fun i =>
    mul_ne_zero (hc x₀ (hIs hx₀)) (mon_ne_zero _ _)
  have hI₀ne : I₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨i, hi⟩ := hIev.exists
    rw [hsplit, hemp, Finset.sum_empty, add_zero] at hi
    exact hterm i hi
  have hgood : ∀ᶠ i in 𝓤, ∑ x ∈ I, c x * mon sys (g x) i = 0 ∧
      ∀ J ∈ I₀.powerset, J.Nonempty → ∑ x ∈ J, c x * mon sys (g x) i ≠ 0 := by
    refine hIev.and ((eventually_all_finset _).2 fun J hJ => ?_)
    rw [Finset.mem_powerset] at hJ
    by_cases hJn : J.Nonempty
    · refine (hproper J (hJ.trans (Finset.erase_subset _ _)) ?_ hJn).mono fun i hi _ => hi
      intro hJI
      have : x₀ ∈ J := hJI ▸ hx₀
      exact (Finset.notMem_erase x₀ I) (hJ this)
    · exact Eventually.of_forall fun i h => absurd h hJn
  -- the `S`-unit equation
  set n := I₀.card
  let eI : Fin n ≃ I₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
  let a : Fin n → ℚ := fun ν => -c (eI ν) / c x₀
  have ha : ∀ ν, a ν ≠ 0 := fun ν =>
    div_ne_zero (neg_ne_zero.2 (hc _ (hIs (Finset.mem_of_mem_erase (eI ν).2))))
      (hc x₀ (hIs hx₀))
  let u : ℕ → Fin n → ℚ := fun i ν => mon sys (g (eI ν)) i / mon sys (g x₀) i
  have hsum : ∀ i (J : Finset (Fin n)), ∑ ν ∈ J, a ν * u i ν =
      -(c x₀ * mon sys (g x₀) i)⁻¹ *
        ∑ x ∈ J.map (eI.toEmbedding.trans (Function.Embedding.subtype _)),
          c x * mon sys (g x) i := by
    intro i J
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [a, u, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype]
    have h1 := hc x₀ (hIs hx₀)
    have h2 := mon_ne_zero (sys := sys) (g x₀) i
    field_simp
  have hmapuniv : (Finset.univ : Finset (Fin n)).map
      (eI.toEmbedding.trans (Function.Embedding.subtype _)) = I₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨ν, rfl⟩
      exact (eI ν).2
    · intro hx
      exact ⟨eI.symm ⟨x, hx⟩, by simp⟩
  have hfin := hSU S n a ha
  have hmem : ∀ᶠ i in 𝓤, ∃ t ∈ hfin.toFinset, u i = t := by
    refine hgood.mono fun i ⟨hI, hJall⟩ => ⟨u i, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ν => ⟨div_ne_zero (mon_ne_zero _ _) (mon_ne_zero _ _), fun p hp hdiv => ?_⟩,
      ?_, fun J hJ => ?_⟩
    · exact ((mon_isSUnit _ i).div (mon_isSUnit _ i)).2 p hp hdiv
    · have := hsum i Finset.univ
      rw [hmapuniv] at this
      rw [this]
      have h0 : ∑ x ∈ I₀, c x * mon sys (g x) i = -(c x₀ * mon sys (g x₀) i) := by
        rw [hsplit] at hI
        linarith
      rw [h0, neg_mul_neg, inv_mul_cancel₀ (hterm i)]
    · rw [hsum i J]
      refine mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (hterm i))) (hJall _ ?_ (hJ.map))
      rw [Finset.mem_powerset]
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ν, -, rfl⟩ := hx
      exact (eI ν).2
  obtain ⟨t, -, ht⟩ := exists_mem_eventually hmem
  obtain ⟨x₁, hx₁⟩ := hI₀ne
  have hconst : g x₁ - g x₀ ∈ Kc sys := by
    refine ⟨t (eI.symm ⟨x₁, hx₁⟩), ht.mono fun i hi => ?_⟩
    rw [mon_sub, ← hi]
    simp [u]
  exact hg x₁ (hIs (Finset.mem_of_mem_erase hx₁)) x₀ (hIs hx₀) (Finset.ne_of_mem_erase hx₁) hconst


end Ns

end CycleProductsFactorComplexityAffineWalks
