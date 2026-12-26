/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsForms

/-!
# The prime `p`, the cut-off `N` and the greatest class (Sections 9.6 and 9.7)

* Local factors: `padicNorm_le_two_rpow`, `row_eq`, `local_mul_sunit`, `local_le_height` are
  the estimates for one row of the product in (3.2) used in Lemma 9.11.
* `exists_Np`: given a constant `C_1`, a cut-off `N` and a prime `p ∈ S` with
  `v_p(M_N(i)) ≥ C_1 k_i` for `𝓤`-almost every `i` (Section 9.6, from (S4)). In the written
  proof `p` is chosen for infinitely many `i`; here it is chosen `𝓤`-almost always.
* `exists_laurent`: for the cut-off `N`, Laurent data `ĝ_1, …, ĝ_𝖽` with `𝖽 ≥ 1`, the
  coefficients `q_b` of `J_{N b}` in the monomials `γ^e`, the greatest exponent `e_*` of
  `q_{b_*}` (for the order "first `ρ`, then a separating functional", see `exists_sep`), and
  `g_* ∈ supp d_{0 b_*}` with `∏ M^{g_*} = u_* γ^{e_*}`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset

variable {S : Finset ℕ} {sys : System S}

/-! ### Local factors -/

/-- `|a|_p ≤ 2^{-t}` when `v_p(a) ≥ t ≥ 0` (or `a = 0`); the bound at `p` in Lemma 9.11. -/
theorem padicNorm_le_two_rpow {p : ℕ} (hp : p.Prime) {a : ℚ} {t : ℝ} (ht : 0 ≤ t)
    (h : a ≠ 0 → t ≤ ((padicValRat p a : ℤ) : ℝ)) :
    ((padicNorm p a : ℚ) : ℝ) ≤ (2 : ℝ) ^ (-t) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [padicNorm.zero, Rat.cast_zero]
    positivity
  have hv := h ha
  rw [padicNorm.eq_zpow_of_nonzero ha]
  push_cast
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-padicValRat p a) = (p : ℝ) ^ (((-padicValRat p a : ℤ) : ℝ)) :=
        (Real.rpow_intCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((-padicValRat p a : ℤ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by push_cast; linarith)
    _ ≤ (2 : ℝ) ^ (-t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)

/-- One row of the product in (3.2) when the form at `p` differs from the coordinate `z` but
the forms at the other places of `S` are `z`: the local product is that of `z`, times
`|w_p / z|_p`. -/
theorem row_eq {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) {z : ℚ} (hz : z ≠ 0) (w : ℕ → ℚ)
    (hw : ∀ q ∈ S, q ≠ p → w q = z) :
    |(z : ℝ)| * ∏ q ∈ S, ((padicNorm q (w q) : ℚ) : ℝ) =
      (|(z : ℝ)| * ∏ q ∈ S, ((padicNorm q z : ℚ) : ℝ)) * ((padicNorm p (w p / z) : ℚ) : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [mul_assoc]
  congr 1
  have h1 : ∀ q ∈ S, ((padicNorm q (w q) : ℚ) : ℝ) = ((padicNorm q z : ℚ) : ℝ) *
      (if q = p then ((padicNorm p (w p / z) : ℚ) : ℝ) else 1) := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      rw [ite_eq_left rfl]
      have e : w q = z * (w q / z) := by field_simp
      conv_lhs => rw [e]
      rw [padicNorm.mul]
      push_cast
      ring
    · rw [ite_eq_right hqp, hw q hq hqp, mul_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_ite_eq' S p,
    ite_eq_left hpS]

/-- The local product of `Y u` with `u ∈ U_S^+` is that of `Y` (product formula for `u`). -/
theorem local_mul_sunit (hS : ∀ p ∈ S, p.Prime) (Y : ℚ) {u : ℚ} (hu : IsSUnit S u) :
    |((Y * u : ℚ) : ℝ)| * ∏ q ∈ S, ((padicNorm q (Y * u) : ℚ) : ℝ) =
      |(Y : ℝ)| * ∏ q ∈ S, ((padicNorm q Y : ℚ) : ℝ) := by
  have h1 : ∏ q ∈ S, ((padicNorm q (Y * u) : ℚ) : ℝ) =
      (∏ q ∈ S, ((padicNorm q Y : ℚ) : ℝ)) * ∏ q ∈ S, ((padicNorm q u : ℚ) : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : Fact q.Prime := ⟨hS q hq⟩
    rw [padicNorm.mul]
    push_cast
    ring
  have h2 := sunit_prod_real hS hu
  rw [h1]
  push_cast
  rw [abs_mul]
  calc |(Y : ℝ)| * |(u : ℝ)| * ((∏ q ∈ S, ((padicNorm q Y : ℚ) : ℝ)) *
        ∏ q ∈ S, ((padicNorm q u : ℚ) : ℝ)) =
      (|(Y : ℝ)| * ∏ q ∈ S, ((padicNorm q Y : ℚ) : ℝ)) *
        (|(u : ℝ)| * ∏ q ∈ S, ((padicNorm q u : ℚ) : ℝ)) := by ring
    _ = _ := by rw [h2, mul_one]

/-- The local product of `Y` is at most `H(Y)` (Lemma 3.1(e) and (3.1)). -/
theorem local_le_height (hS : ∀ p ∈ S, p.Prime) (Y : ℚ) :
    |(Y : ℝ)| * ∏ q ∈ S, ((padicNorm q Y : ℚ) : ℝ) ≤ (height Y : ℝ) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · simp only [Rat.cast_zero, abs_zero, zero_mul]
    exact Nat.cast_nonneg _
  have := abs_mul_prod_padicNorm_le_height hS hY
  have h : (((|Y| * ∏ p ∈ S, padicNorm p Y : ℚ)) : ℝ) ≤ ((height Y : ℚ) : ℝ) := by
    exact_mod_cast this
  push_cast at h
  exact h

/-! ### The cut-off `N` and the prime `p` -/

/-- Section 9.6: for any constant `C_1` there are `N` and `p ∈ S` with `N ≤ N_i` and
`v_p(M_N(i)) ≥ C_1 k_i` for `𝓤`-almost every `i`. By (S4), with `Λ = ∑_p λ_p`, if every
`v_q(M_N)` were below `C_1 k` then `c N k - C_* < Λ C_1 k`, which fails once `c N ≥ (C_1 + 1) Λ`
and `k ≥ C_* / Λ`. -/
theorem exists_Np (C₁ : ℝ) : ∃ N : ℕ, ∃ p ∈ S, ∀ᶠ i in 𝓤, N ≤ sys.N i ∧
    C₁ * (sys.k i : ℝ) ≤ ((padicValRat p (sys.M i N) : ℤ) : ℝ) := by
  set Λ := ∑ p ∈ S, sys.lam p with hΛ
  have hΛpos : 0 < Λ := sys.lam_sum_pos
  obtain ⟨N, hN⟩ := exists_nat_ge ((C₁ + 1) * Λ / sys.c)
  have hcN : (C₁ + 1) * Λ ≤ sys.c * N := by
    rw [div_le_iff₀ sys.c_pos] at hN
    linarith
  obtain ⟨q₀, hq₀S, hq₀⟩ : ∃ q ∈ S, 0 < sys.lam q := by
    have : ∑ p ∈ S, (0 : ℝ) < ∑ p ∈ S, sys.lam p := by simpa using sys.lam_sum_pos
    exact Finset.exists_lt_of_sum_lt this
  have hev : ∀ᶠ i in 𝓤, ∃ p ∈ S, N ≤ sys.N i ∧
      C₁ * (sys.k i : ℝ) ≤ ((padicValRat p (sys.M i N) : ℤ) : ℝ) := by
    have h1 := ev_of_atTop (sys.tendsto_N.eventually_ge_atTop N)
    have h2 := (tendsto_k_U sys).eventually_ge_atTop (sys.Cs / Λ)
    refine (h1.and h2).mono fun i ⟨hi1, hi2⟩ => ?_
    by_contra hcon
    push Not at hcon
    have hlt : ∀ p ∈ S, ((padicValRat p (sys.M i N) : ℤ) : ℝ) < C₁ * (sys.k i : ℝ) :=
      fun p hp => hcon p hp hi1
    have hsum : ∑ p ∈ S, sys.lam p * ((padicValRat p (sys.M i N) : ℤ) : ℝ) <
        ∑ p ∈ S, sys.lam p * (C₁ * (sys.k i : ℝ)) :=
      Finset.sum_lt_sum (fun p hp => mul_le_mul_of_nonneg_left (hlt p hp).le
        (sys.lam_nonneg p hp)) ⟨q₀, hq₀S, mul_lt_mul_of_pos_left (hlt q₀ hq₀S) hq₀⟩
    rw [← Finset.sum_mul] at hsum
    have hS4 := sys.S4 i N hi1
    have hk := k_pos (sys := sys) i
    have h3 : sys.Cs ≤ Λ * (sys.k i : ℝ) := by
      rw [div_le_iff₀ hΛpos] at hi2
      linarith
    have h4 : (C₁ + 1) * Λ * (sys.k i : ℝ) ≤ sys.c * N * (sys.k i : ℝ) :=
      mul_le_mul_of_nonneg_right hcN hk.le
    rw [← hΛ] at hsum
    nlinarith
  obtain ⟨p, hp, h⟩ := exists_mem_eventually hev
  exact ⟨N, p, hp, h⟩

/-- `∏ M^{δ_N} = M_N` is not `𝓤`-almost constant when `v_p(M_N) ≥ C_1 k` with `C_1 > 0`; so
`𝖽 ≥ 1` in Section 9.7. -/
theorem δe_notMem_Kc {N p : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h : ∀ᶠ i in 𝓤, C₁ * (sys.k i : ℝ) ≤ ((padicValRat p (sys.M i N) : ℤ) : ℝ)) :
    δe N ∉ Kc sys := by
  intro hK
  obtain ⟨u, hu⟩ := mem_Kc.1 hK
  have hk := (tendsto_k_U sys).eventually_gt_atTop
    ((|((padicValRat p u : ℤ) : ℝ)| + 1) / C₁)
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := (h.and (hu.and ((ev_mon_δe (sys := sys) N).and hk))).exists
  rw [← hi3, hi2] at hi1
  rw [div_lt_iff₀ hC₁] at hi4
  have := le_abs_self ((padicValRat p u : ℤ) : ℝ)
  linarith

/-! ### Laurent data and the greatest class -/

/-- Section 9.7 up to the choice of the box: for the cut-off `N` (with `δ_N ∉ K`) there are
Laurent data `ĝ` with `𝖽 ≥ 1` and injective classes, the coefficients `q_b` of `J_{N b}` in the
monomials `γ^e` (so that (9.8) and Lemma 9.9(a) give `∑_b q_b(γ) Z_b = D M_N ξ_N`), an
exponent `e_*` with `q_{b_*, e_*} ≠ 0` which is greatest in `supp q_{b_*}` for the order
"first `ρ(γ^e)`, then a separating functional", and `g_* ∈ supp d_{0 b_*}` with
`∏ M^{g_*} = u_* γ^{e_*}`.

The exponents of `q_{b_*}` come from those of `J_{N b_*}`; those of `J_{N b_*} - d_{0 b_*}`
have rate at most `ρ_max - η` (Lemma 9.9(b)), and among the exponents of `d_{0 b_*}` of rate
`ρ_max` the classes are distinct (reducedness), so the coefficient at `e_*` is a single nonzero
term `d_{0 b_*, g_*} u_*`. -/
theorem exists_laurent (A : Adapted sys) (bs : Fin A.r) (N : ℕ) (hδ : δe N ∉ Kc sys)
    {ρm : ℝ} (hle : ∀ g ∈ (A.d 0 bs).support, ρ sys g ≤ ρm)
    (hatt : ∃ g ∈ (A.d 0 bs).support, ρ sys g = ρm)
    (hrest : ∀ g ∈ (Jf sys A N bs - A.d 0 bs).support, ρ sys g ≤ ρm - sys.η) :
    ∃ (d : ℕ) (ĝ : Fin d → ℕ →₀ ℤ) (q : Fin A.r → (Fin d → ℤ) →₀ ℚ) (es : Fin d → ℤ)
      (f₁ f₂ : (Fin d → ℤ) →+ ℝ) (gs : ℕ →₀ ℤ) (us : ℚ), 1 ≤ d ∧
      (∀ e e' : Fin d → ℤ, γexp ĝ e - γexp ĝ e' ∈ Kc sys → e = e') ∧ q bs es ≠ 0 ∧
      (∀ v ∈ (q bs).support, v ≠ es → f₁ v < f₁ es ∨ (f₁ v = f₁ es ∧ f₂ v < f₂ es)) ∧
      gs ∈ (A.d 0 bs).support ∧ us ≠ 0 ∧
      (∀ᶠ i in 𝓤, mon sys gs i = us * mon sys (γexp ĝ es) i) ∧
      ∀ᶠ i in 𝓤, ∑ b, evE sys ĝ (q b) i * sys.Y i (A.idx b) =
        evF sys A.D i * (sys.M i N * sys.ξ i N) := by
  classical
  have hred : Reduced sys (A.d 0 bs) := A.d_red 0 bs
  set G0 : Finset (ℕ →₀ ℤ) := (univ.biUnion fun b => (Jf sys A N b).support) ∪ {δe N} with hG0
  obtain ⟨d, ĝ, hinj, hcls⟩ := exists_lattice (sys := sys) G0
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    obtain ⟨e, he⟩ := hcls (δe N) (by simp [hG0])
    subst hd0
    have h0 : γexp ĝ e = 0 := by simp [γexp]
    rw [h0, sub_zero] at he
    exact hδ he
  choose! eOf heOf using hcls
  have hu : ∀ g ∈ G0, ∃ u : ℚ, u ≠ 0 ∧
      ∀ᶠ i in 𝓤, mon sys g i = u * mon sys (γexp ĝ (eOf g)) i := by
    intro g hg
    obtain ⟨u, hu⟩ := mem_Kc.1 (heOf g hg)
    refine ⟨u, ?_, hu.mono fun i hi => ?_⟩
    · obtain ⟨i, hi⟩ := hu.exists
      rw [← hi]
      exact mon_ne_zero _ _
    · rw [mon_sub] at hi
      rw [← hi]
      field_simp [mon_ne_zero (sys := sys) (γexp ĝ (eOf g)) i]
  choose! uOf huOf using hu
  have hJsub : ∀ b, (Jf sys A N b).support ⊆ G0 := fun b g hg =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, hg⟩)
  set q : Fin A.r → (Fin d → ℤ) →₀ ℚ := fun b => conv eOf uOf (Jf sys A N b) with hq
  have hrel : ∀ᶠ i in 𝓤, ∑ b, evE sys ĝ (q b) i * sys.Y i (A.idx b) =
      evF sys A.D i * (sys.M i N * sys.ξ i N) := by
    have h1 : ∀ᶠ i in 𝓤, ∀ b, evE sys ĝ (q b) i = evF sys (Jf sys A N b) i :=
      eventually_all.2 fun b => evE_conv ĝ eOf uOf _ fun g hg => (huOf g (hJsub b hg)).2
    refine (h1.and (Jf_rel A N)).mono fun i ⟨h1, h2⟩ => ?_
    simp only [h1]
    exact h2
  -- the part of `J_{N b_*}` other than `d_{0 b_*}`
  set R := Jf sys A N bs - A.d 0 bs with hR
  have hJ : Jf sys A N bs = A.d 0 bs + R := by rw [hR]; abel
  have hρR : ∀ g ∈ R.support, ρ sys g < ρm := fun g hg =>
    (hrest g hg).trans_lt (by linarith [sys.η_pos])
  have hJval : ∀ g, ρ sys g = ρm → Jf sys A N bs g = A.d 0 bs g := by
    intro g hg
    rw [hJ, Finsupp.add_apply, Finsupp.notMem_support_iff.1 fun h => (hρR g h).ne hg, add_zero]
  -- the greatest class
  set Etop := ((A.d 0 bs).support.filter fun g => ρ sys g = ρm).image eOf with hEtop
  have hEne : Etop.Nonempty := by
    obtain ⟨g₁, hg₁, hg₁ρ⟩ := hatt
    exact ⟨eOf g₁, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg₁, hg₁ρ⟩)⟩
  obtain ⟨ℓ, es, hes, hsep⟩ := exists_sep Etop hEne
  obtain ⟨gs, hgs, rfl⟩ := Finset.mem_image.1 hes
  obtain ⟨hgsT, hgsρ⟩ := Finset.mem_filter.1 hgs
  have hgsJ : gs ∈ (Jf sys A N bs).support := by
    rw [Finsupp.mem_support_iff, hJval gs hgsρ]
    exact Finsupp.mem_support_iff.1 hgsT
  have hgsG : gs ∈ G0 := hJsub bs hgsJ
  let f₁ : (Fin d → ℤ) →+ ℝ :=
    { toFun := fun e => ρ sys (γexp ĝ e)
      map_zero' := by
        have : γexp ĝ (0 : Fin d → ℤ) = 0 := by simp [γexp]
        simp only [this]
        exact ρ_of_mem_Kc (Kc sys).zero_mem
      map_add' := fun e e' => by simp only [γexp_add, ρ_add] }
  have hf₁ : ∀ g ∈ G0, f₁ (eOf g) = ρ sys g := fun g hg =>
    (ρ_eq_of_sub_mem (heOf g hg)).symm
  refine ⟨d, ĝ, q, eOf gs, f₁, ℓ, gs, uOf gs, hd, hinj, ?_, ?_, hgsT, (huOf gs hgsG).1,
    (huOf gs hgsG).2, hrel⟩
  · -- `q_{b_*, e_*} = d_{0 b_*, g_*} u_* ≠ 0`
    change conv eOf uOf (Jf sys A N bs) (eOf gs) ≠ 0
    rw [conv_apply, Finset.sum_eq_single gs]
    · rw [hJval gs hgsρ]
      exact mul_ne_zero (Finsupp.mem_support_iff.1 hgsT) (huOf gs hgsG).1
    · intro g hg hne
      exfalso
      obtain ⟨hgJ, hge⟩ := Finset.mem_filter.1 hg
      have hgG := hJsub bs hgJ
      have hgρ : ρ sys g = ρm := by rw [← hf₁ g hgG, hge, hf₁ gs hgsG, hgsρ]
      have hgT : g ∈ (A.d 0 bs).support := by
        rw [Finsupp.mem_support_iff, ← hJval g hgρ]
        exact Finsupp.mem_support_iff.1 hgJ
      apply hred g hgT gs hgsT hne
      have := (Kc sys).sub_mem (heOf g hgG) (heOf gs hgsG)
      rw [hge] at this
      simpa using this
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hgsJ, (rfl : eOf gs = eOf gs)⟩) h
  · -- `e_*` is greatest
    intro v hv hne
    obtain ⟨g, hgJ, rfl⟩ := Finset.mem_image.1 (support_conv eOf uOf _ hv)
    have hgG := hJsub bs hgJ
    rw [hf₁ g hgG, hf₁ gs hgsG, hgsρ]
    have hgJ' := hgJ
    rw [hJ] at hgJ'
    rcases Finset.mem_union.1 (Finsupp.support_add hgJ') with hgT | hgR
    · rcases (hle g hgT).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hsep _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hgT, heq⟩))
          hne⟩
    · exact Or.inl (hρR g hgR)

end Ns

end CycleProductsFactorComplexityAffineWalks
