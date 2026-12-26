/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsVal

/-!
# Lemma 9.11 and the end of the proof of Proposition 9.1

`forms_contra` is Lemma 9.11 together with the final step of Section 9.7: for the box
`ℬ = {-(t+K), …, t+K}^𝖽` with `t = 2K𝖽 + 1` (`K` bounds the coordinates of the exponents of
the `q_b`) and `Σ = {-t, …, t}^𝖽`, the vectors `z(i) = (Z_b γ^e)_{(b,e)}` satisfy (3.2) for the
coordinate forms at `∞` and at the primes of `S` other than `p`, and the forms `formP` at `p`;
Corollary 3.4 (`subspace_U`) gives a relation `∑ a_{b,e} Z_b γ^e = 0`, which Lemma 9.8(a)
(`Adapted.indep`) and Lemma 9.3 (`indep`) force to be trivial.

The product in (3.2) is bounded row by row, using the product formula for the `S`-units `γ^e`:
a coordinate row contributes at most `H(Z_b) ≤ 2^{C_0 k}`, a row `𝓛_s` at most
`2^{C_0 k} |D M_N ξ_N / (Z_{b_*} γ^{e_*})|_p ≤ 2^{(C_0 - V) k}` with `V = 2 C_0 r + 1`; since
`|ℬ| ≤ 2|Σ|` the product is at most `2^{-k}`. This replaces the bookkeeping with `C_2`, `C_3`
of the written proof (the exponent `ε` is `1 / C_2` for a height bound `2^{C_2 k}`).

`false_of_system` assembles Proposition 9.1: an adapted basis (Lemmas 9.7–9.8), the column `b_*`
and Lemma 9.9, the constant `C_1` (uniform over the exponents of `d_{0 b_*}`), the cut-off `N`
and the prime `p` (Section 9.6), the Laurent data (Section 9.7), and the valuation estimate
`v_p(D M_N ξ_N / (Z_{b_*} γ^{e_*})) ≥ V k`, for `𝓤`-almost every index at which
`D M_N ξ_N ≠ 0`, from (S2), (S4), (S5).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset

variable {S : Finset ℕ} {sys : System S}

/-- Lemma 9.11 and the end of Section 9.7. Given the Laurent data, the coefficients `q_b` with
`∑_b q_b(γ) Z_b = W`, the greatest exponent `e_*` of `q_{b_*}`, and a prime `p ∈ S` with
`v_p(W / (Z_{b_*} γ^{e_*})) ≥ (2 C_0 r + 1) k` whenever `W ≠ 0`, there is a contradiction. -/
theorem forms_contra (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (hS : ∀ p ∈ S, p.Prime) (A : Adapted sys) {d : ℕ} (hd : 1 ≤ d) (ĝ : Fin d → ℕ →₀ ℤ)
    (hinj : ∀ e e' : Fin d → ℤ, γexp ĝ e - γexp ĝ e' ∈ Kc sys → e = e')
    (q : Fin A.r → (Fin d → ℤ) →₀ ℚ) (bs : Fin A.r) (es : Fin d → ℤ)
    (f₁ f₂ : (Fin d → ℤ) →+ ℝ) (hq0 : q bs es ≠ 0)
    (hq : ∀ v ∈ (q bs).support, v ≠ es → f₁ v < f₁ es ∨ (f₁ v = f₁ es ∧ f₂ v < f₂ es))
    {p : ℕ} (hpS : p ∈ S) (W : ℕ → ℚ)
    (hrel : ∀ᶠ i in 𝓤, ∑ b, evE sys ĝ (q b) i * sys.Y i (A.idx b) = W i)
    (hW : ∀ᶠ i in 𝓤, W i ≠ 0 → (2 * max sys.C₀ 0 * A.r + 1) * (sys.k i : ℝ) ≤
      ((padicValRat p (W i / (sys.Y i (A.idx bs) * mon sys (γexp ĝ es) i)) : ℤ) : ℝ)) :
    False := by
  classical
  have hp := hS p hpS
  set C₀' := max sys.C₀ 0 with hC₀'
  have hC₀'0 : 0 ≤ C₀' := le_max_right _ _
  set V : ℝ := 2 * C₀' * A.r + 1 with hV
  have hV0 : 0 ≤ V := by positivity
  -- the bound `K` on the coordinates of the exponents of the `q_b`
  set K : ℕ := ∑ b, ∑ v ∈ (q b).support, ∑ ν, (v ν).natAbs with hKdef
  have hK : ∀ b, ∀ v ∈ (q b).support, ∀ ν, |v ν| ≤ K := by
    intro b v hv ν
    have h1 : (v ν).natAbs ≤ ∑ ν', (v ν').natAbs :=
      Finset.single_le_sum (f := fun ν' => (v ν').natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ν)
    have h2 : ∑ ν', (v ν').natAbs ≤ ∑ v' ∈ (q b).support, ∑ ν', (v' ν').natAbs :=
      Finset.single_le_sum (f := fun v' => ∑ ν', (v' ν').natAbs) (fun _ _ => Nat.zero_le _) hv
    have h3 : ∑ v' ∈ (q b).support, ∑ ν', (v' ν').natAbs ≤ K :=
      Finset.single_le_sum (f := fun b' => ∑ v' ∈ (q b').support, ∑ ν', (v' ν').natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans (h2.trans h3)
  -- the boxes
  set t : ℕ := 2 * K * d + 1 with ht
  set Sh := box d t with hSh
  set B := box d (t + K) with hB
  have hBS : B.card ≤ 2 * Sh.card := by
    rw [hB, hSh, card_box, card_box]
    exact box_count K d
  have hsB : ∀ s ∈ Sh, ∀ v : Fin d → ℤ, (∀ ν, |v ν| ≤ K) → s + v ∈ B := by
    intro s hs v hv
    refine mem_box.2 fun ν => ?_
    have h1 := mem_box.1 hs ν
    have h2 := hv ν
    calc |(s + v) ν| = |s ν + v ν| := rfl
      _ ≤ |s ν| + |v ν| := abs_add_le _ _
      _ ≤ ((t + K : ℕ) : ℤ) := by push_cast; linarith
  have hesB : es ∈ B := by
    have := hsB 0 (mem_box.2 fun ν => by simp) es (hK bs es (Finsupp.mem_support_iff.2 hq0))
    rwa [zero_add] at this
  -- the variables and the forms
  let κ := Fin A.r × B
  let z : ℕ → κ → ℚ := fun i x => sys.Y i (A.idx x.1) * mon sys (γexp ĝ (x.2 : Fin d → ℤ)) i
  let L₀ : κ → κ → ℚ := fun x y => if x = y then 1 else 0
  let L : ℕ → κ → κ → ℚ := fun q' => if q' = p then formP B Sh q bs es else L₀
  have hL : ∀ q' ∈ S, LinearIndependent ℚ (L q') := by
    intro q' _
    by_cases h : q' = p
    · change LinearIndependent ℚ (if q' = p then formP B Sh q bs es else L₀)
      rw [ite_eq_left h]
      exact li_formP B Sh q bs es f₁ f₂ hq0 hq
    · change LinearIndependent ℚ (if q' = p then formP B Sh q bs es else L₀)
      rw [ite_eq_right h]
      exact li_coord κ
  have hκ : 2 ≤ Fintype.card κ := by
    have hr : 1 ≤ A.r := Fin.pos bs
    have hB3 : 3 ≤ B.card := by
      rw [hB, card_box]
      calc 3 ≤ 2 * (t + K) + 1 := by omega
        _ = (2 * (t + K) + 1) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (t + K) + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    simp only [κ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    nlinarith
  -- the rows `𝓛_s`
  set Tset : Finset κ :=
    Finset.univ.filter (fun x : κ => x.1 = bs ∧ (x.2 : Fin d → ℤ) - es ∈ Sh) with hTset
  have hTcard : Sh.card ≤ Tset.card := by
    calc Sh.card ≤ (Tset.image fun x : κ => (x.2 : Fin d → ℤ) - es).card :=
          Finset.card_le_card fun s hs => Finset.mem_image.2
            ⟨(bs, ⟨s + es, hsB s hs es (hK bs es (Finsupp.mem_support_iff.2 hq0))⟩),
              Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, by simpa using hs⟩, by simp⟩
      _ ≤ Tset.card := Finset.card_image_le
  have hcoord : ∀ x (w : κ → ℚ), ∑ y, L₀ x y * w y = w x := fun x w => by
    simp only [L₀, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  -- the height constant
  set C₂ : ℝ := ∑ x : κ, (C₀' + monC sys (γexp ĝ (x.2 : Fin d → ℤ))) + 1 with hC₂
  have hC₂pos : 0 < C₂ := by
    have := Finset.sum_nonneg fun (x : κ) (_ : x ∈ Finset.univ) =>
      add_nonneg hC₀'0 (monC_nonneg (sys := sys) (γexp ĝ (x.2 : Fin d → ℤ)))
    linarith
  have hz : ∀ᶠ i in 𝓤, z i ≠ 0 ∧ (∀ x, IsSInt S (z i x)) ∧
      (∏ x, |((∑ y, L₀ x y * z i y : ℚ) : ℝ)|) *
          ∏ q' ∈ S, ∏ x, ((padicNorm q' (∑ y, L q' x y * z i y) : ℚ) : ℝ) ≤
        (∏ x, (height (z i x) : ℝ)) ^ (-(1 / C₂)) := by
    refine (hrel.and (hW.and (A.Z_ne bs))).mono fun i ⟨hreli, hWi, hZi⟩ => ?_
    refine ⟨fun h0 => ?_, fun x => (sys.Y_sint i _).mul (mon_isSUnit _ i).isSInt, ?_⟩
    · have := congrFun h0 (bs, ⟨es, hesB⟩)
      exact mul_ne_zero hZi (mon_ne_zero _ i) this
    simp only [hcoord]
    rw [prod_places]
    have hk := k_pos (sys := sys) i
    -- each row
    have hrow : ∀ x : κ, |((z i x : ℚ) : ℝ)| *
        ∏ q' ∈ S, ((padicNorm q' (∑ y, L q' x y * z i y) : ℚ) : ℝ) ≤
          (2 : ℝ) ^ ((C₀' - if x ∈ Tset then V else 0) * (sys.k i : ℝ)) := by
      intro x
      have hzx : |((z i x : ℚ) : ℝ)| * ∏ q' ∈ S, ((padicNorm q' (z i x) : ℚ) : ℝ) ≤
          (2 : ℝ) ^ (C₀' * (sys.k i : ℝ)) := by
        simp only [z]
        rw [local_mul_sunit hS _ (mon_isSUnit _ i)]
        exact (local_le_height hS _).trans ((sys.S2Y i _).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le)))
      by_cases hxT : x ∈ Tset
      · rw [ite_eq_left hxT]
        have hxT' := (Finset.mem_filter.1 hxT).2
        have hz0 : z i x ≠ 0 := by
          simp only [z]
          rw [hxT'.1]
          exact mul_ne_zero hZi (mon_ne_zero _ i)
        rw [row_eq hp hpS hz0 (fun q' => ∑ y, L q' x y * z i y) fun q' _ hq' => by
          change ∑ y, (if q' = p then formP B Sh q bs es else L₀) x y * z i y = z i x
          rw [ite_eq_right hq']
          exact hcoord x (z i)]
        -- the row at `p` is `γ^s W`
        have hLp : ∑ y, L p x y * z i y =
            mon sys (γexp ĝ ((x.2 : Fin d → ℤ) - es)) i * W i := by
          change ∑ y, (if p = p then formP B Sh q bs es else L₀) x y * z i y = _
          rw [ite_eq_left rfl]
          rw [formP_apply_L B Sh q bs es x hxT'
            (fun b e => sys.Y i (A.idx b) * mon sys (γexp ĝ e) i)
            (fun b v hv => hsB _ hxT'.2 v (hK b v hv))]
          rw [← hreli, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [evE_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [γexp_add, mon_add]
          ring
        have hm : mon sys (γexp ĝ (x.2 : Fin d → ℤ)) i =
            mon sys (γexp ĝ ((x.2 : Fin d → ℤ) - es)) i * mon sys (γexp ĝ es) i := by
          rw [← mon_add, ← γexp_add, sub_add_cancel]
        have hquot : (∑ y, L p x y * z i y) / z i x =
            W i / (sys.Y i (A.idx bs) * mon sys (γexp ĝ es) i) := by
          rw [hLp]
          simp only [z]
          rw [hxT'.1, hm]
          have h1 := mon_ne_zero (sys := sys) (γexp ĝ ((x.2 : Fin d → ℤ) - es)) i
          have h2 := mon_ne_zero (sys := sys) (γexp ĝ es) i
          field_simp
        have hpn : ((padicNorm p ((∑ y, L p x y * z i y) / z i x) : ℚ) : ℝ) ≤
            (2 : ℝ) ^ (-(V * (sys.k i : ℝ))) := by
          rw [hquot]
          refine padicNorm_le_two_rpow hp (by positivity) fun hne => hWi fun hW0 => hne ?_
          rw [hW0, zero_div]
        calc (|((z i x : ℚ) : ℝ)| * ∏ q ∈ S, ((padicNorm q (z i x) : ℚ) : ℝ)) *
              ((padicNorm p ((∑ y, L p x y * z i y) / z i x) : ℚ) : ℝ)
            ≤ (2 : ℝ) ^ (C₀' * (sys.k i : ℝ)) * (2 : ℝ) ^ (-(V * (sys.k i : ℝ))) :=
              mul_le_mul hzx hpn (by exact_mod_cast padicNorm.nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ((C₀' - V) * (sys.k i : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]
              ring_nf
      · rw [ite_eq_right hxT, sub_zero]
        have hw : ∀ q' ∈ S, ∑ y, L q' x y * z i y = z i x := by
          intro q' _
          change ∑ y, (if q' = p then formP B Sh q bs es else L₀) x y * z i y = z i x
          by_cases hq' : q' = p
          · rw [ite_eq_left hq']
            exact formP_apply_coord B Sh q bs es x
              (fun h => hxT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (z i)
          · rw [ite_eq_right hq']
            exact hcoord x (z i)
        rw [Finset.prod_congr rfl fun q' hq' => by rw [hw q' hq']]
        exact hzx
    -- the product
    have hprod : ∏ x : κ, (|((z i x : ℚ) : ℝ)| *
        ∏ q' ∈ S, ((padicNorm q' (∑ y, L q' x y * z i y) : ℚ) : ℝ)) ≤
          (2 : ℝ) ^ (-(sys.k i : ℝ)) := by
      refine (Finset.prod_le_prod₀ (fun x _ => mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun q' _ => by exact_mod_cast padicNorm.nonneg _))
        fun x _ => hrow x).trans ?_
      rw [← Real.rpow_sum_of_pos (by norm_num), ← Finset.sum_mul]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hsum : ∑ x : κ, (C₀' - if x ∈ Tset then V else 0) =
          (Fintype.card κ : ℝ) * C₀' - (Tset.card : ℝ) * V := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      have hcardκ : (Fintype.card κ : ℝ) = A.r * B.card := by
        simp [κ, Fintype.card_prod]
      have h1 : (B.card : ℝ) ≤ 2 * Tset.card := by
        exact_mod_cast hBS.trans (by omega : 2 * Sh.card ≤ 2 * Tset.card)
      have h2 : (1 : ℝ) ≤ Tset.card := by
        have : 1 ≤ Sh.card := by
          rw [hSh, card_box]
          exact Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this.trans hTcard
      rw [hsum, hcardκ]
      have hr0 : (0 : ℝ) ≤ A.r := Nat.cast_nonneg _
      have key := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr0 hC₀'0)
      have h3 : (A.r : ℝ) * B.card * C₀' - Tset.card * V ≤ -1 := by
        rw [hV]
        linarith
      have := mul_le_mul_of_nonneg_right h3 hk.le
      linarith
    -- the heights
    have hH : (∏ x : κ, (height (z i x) : ℝ)) ≤ (2 : ℝ) ^ (C₂ * (sys.k i : ℝ)) := by
      calc (∏ x : κ, (height (z i x) : ℝ)) ≤ ∏ x : κ,
            (2 : ℝ) ^ ((C₀' + monC sys (γexp ĝ (x.2 : Fin d → ℤ))) * (sys.k i : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x _ => ?_
            calc (height (z i x) : ℝ) ≤ (height (sys.Y i (A.idx x.1)) : ℝ) *
                  (height (mon sys (γexp ĝ (x.2 : Fin d → ℤ)) i) : ℝ) := by
                  exact_mod_cast height_mul_le _ _
              _ ≤ (2 : ℝ) ^ (C₀' * (sys.k i : ℝ)) *
                  (2 : ℝ) ^ (monC sys (γexp ĝ (x.2 : Fin d → ℤ)) * (sys.k i : ℝ)) :=
                  mul_le_mul ((sys.S2Y i _).trans (Real.rpow_le_rpow_of_exponent_le
                    (by norm_num) (mul_le_mul_of_nonneg_right (le_max_left _ _) hk.le)))
                    (height_mon _ i) (Nat.cast_nonneg _) (by positivity)
              _ = _ := by
                  rw [← Real.rpow_add (by norm_num)]
                  ring_nf
        _ = (2 : ℝ) ^ ((∑ x : κ, (C₀' + monC sys (γexp ĝ (x.2 : Fin d → ℤ)))) *
              (sys.k i : ℝ)) := by
            rw [← Real.rpow_sum_of_pos (by norm_num), Finset.sum_mul]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by rw [hC₂]; linarith) hk.le)
    calc _ ≤ (2 : ℝ) ^ (-(sys.k i : ℝ)) := hprod
      _ = ((2 : ℝ) ^ (C₂ * (sys.k i : ℝ))) ^ (-(1 / C₂)) := by
          rw [← Real.rpow_mul (by norm_num)]
          congr 1
          field_simp
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos
          (lt_of_lt_of_le one_pos (Finset.one_le_prod₀ fun x _ => by
            exact_mod_cast one_le_height _)) hH
          (neg_nonpos.2 (one_div_pos.2 hC₂pos).le)
  -- the relation given by the Subspace Theorem is trivial
  obtain ⟨a, ha0, ha⟩ := subspace_U hST hS hκ L₀ L (li_coord κ) hL (one_div_pos.2 hC₂pos) z hz
  let P : Fin A.r → Fm := fun b => ∑ e : B, Finsupp.single (γexp ĝ (e : Fin d → ℤ)) (a (b, e))
  have hPev : ∀ b i, evF sys (P b) i = ∑ e : B, a (b, e) * mon sys (γexp ĝ (e : Fin d → ℤ)) i := by
    intro b i
    simp only [P]
    rw [evF_sum]
    simp only [evF_single]
  have hPz : ∀ᶠ i in 𝓤, ∑ b, evF sys (P b) i * sys.Y i (A.idx b) = 0 := by
    refine ha.mono fun i hi => ?_
    rw [← hi, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hPev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [z]
    ring
  obtain ⟨x₀, hx₀⟩ : ∃ x, a x ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0 (funext h)
  have hP0 := A.indep P hPz x₀.1
  set s' := (Finset.univ : Finset B).filter (fun e => a (x₀.1, e) ≠ 0) with hs'
  have hs'ne : s'.Nonempty := ⟨x₀.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀⟩⟩
  have hind := indep (sys := sys) hSU s' (fun e => γexp ĝ (e : Fin d → ℤ))
    (fun e _ e' _ hne h => hne (Subtype.ext (hinj _ _ h))) (fun e => a (x₀.1, e))
    (fun e he => (Finset.mem_filter.1 he).2) hs'ne
  obtain ⟨i, hi1, hi2⟩ := (hP0.and hind).exists
  apply hi2
  rw [hPev] at hi1
  rw [hs', Finset.sum_filter_of_ne (fun e _ h => left_ne_zero_of_mul h)]
  exact hi1

/-- Proposition 9.1: there is no system. -/
theorem false_of_system (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (hS : ∀ p ∈ S, p.Prime) (sys : System S) : False := by
  classical
  obtain ⟨A⟩ := exists_adapted hSU hST hS (sys := sys)
  obtain ⟨bs, hbs⟩ := exists_bstar A
  obtain ⟨-, hle, hatt, hrest⟩ := lead hSU hST hS A hbs
  obtain ⟨CD, hCD⟩ := A.D_gd.1
  set V : ℝ := 2 * max sys.C₀ 0 * A.r + 1 with hV
  have hV0 : 0 ≤ V := by positivity
  set Sm := ∑ g ∈ (A.d 0 bs).support, monC sys g with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun g _ => monC_nonneg g
  -- the constant `C_1`, fixed before `N`
  set C₁ : ℝ := max CD 0 + max sys.C₀ 0 + Sm + max sys.Bs 0 + V + 1 with hC₁
  have hC₁pos : 0 < C₁ := by
    have := le_max_right CD 0
    have := le_max_right sys.C₀ 0
    have := le_max_right sys.Bs 0
    linarith
  obtain ⟨N, p, hpS, hNp⟩ := exists_Np (sys := sys) C₁
  have hp := hS p hpS
  have hδ := δe_notMem_Kc hC₁pos (hNp.mono fun i hi => hi.2)
  obtain ⟨d, ĝ, q, es, f₁, f₂, gs, us, hd, hinj, hq0, hq, hgsT, hus0, hus, hrel⟩ :=
    exists_laurent A bs N hδ hle hatt (hrest N)
  refine forms_contra hSU hST hS A hd ĝ hinj q bs es f₁ f₂ hq0 hq hpS _ hrel ?_
  have hku := (tendsto_k_U sys).eventually_ge_atTop (|((padicValRat p us : ℤ) : ℝ)|)
  refine (hNp.and (hCD.and (A.D_gd.2.and ((A.Z_ne bs).and (hus.and hku))))).mono
    fun i ⟨⟨hNi, hMi⟩, hDi, hD0, hZi, husi, hki⟩ hW0 => ?_
  have : Fact p.Prime := ⟨hp⟩
  have hM0 : sys.M i N ≠ 0 := fun h => hW0 (by rw [h, zero_mul, mul_zero])
  have hξ0 : sys.ξ i N ≠ 0 := fun h => hW0 (by rw [h, mul_zero, mul_zero])
  have hmg := mon_ne_zero (sys := sys) gs i
  have hmγ := mon_ne_zero (sys := sys) (γexp ĝ es) i
  have hquot : evF sys A.D i * (sys.M i N * sys.ξ i N) /
      (sys.Y i (A.idx bs) * mon sys (γexp ĝ es) i) =
        evF sys A.D i * sys.M i N * sys.ξ i N * us / (sys.Y i (A.idx bs) * mon sys gs i) := by
    rw [husi]
    field_simp
  rw [hquot, padicValRat.div (mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 hM0) hξ0) hus0)
    (mul_ne_zero hZi hmg), padicValRat.mul (mul_ne_zero (mul_ne_zero hD0 hM0) hξ0) hus0,
    padicValRat.mul (mul_ne_zero hD0 hM0) hξ0, padicValRat.mul hD0 hM0,
    padicValRat.mul hZi hmg]
  push_cast
  have hk := k_pos (sys := sys) i
  have b1 := abs_le.1 (abs_padicValRat_le_of_height_le hp hD0 hDi)
  have b2 := sys.S5 i N hNi hξ0 p hpS
  have b3 := abs_le.1 (abs_padicValRat_le_of_height_le hp hZi (sys.S2Y i (A.idx bs)))
  have b4 := abs_le.1 (abs_padicValRat_le_of_height_le hp hmg (height_mon gs i))
  have b5 : monC sys gs ≤ Sm := Finset.single_le_sum (fun g _ => monC_nonneg g) hgsT
  have b6 := neg_abs_le ((padicValRat p us : ℤ) : ℝ)
  have m1 := mul_le_mul_of_nonneg_right (le_max_left CD 0) hk.le
  have m2 := mul_le_mul_of_nonneg_right (le_max_left sys.C₀ 0) hk.le
  have m3 := mul_le_mul_of_nonneg_right (le_max_left sys.Bs 0) hk.le
  have m4 := mul_le_mul_of_nonneg_right b5 hk.le
  have e1 : C₁ * (sys.k i : ℝ) = max CD 0 * (sys.k i : ℝ) + max sys.C₀ 0 * (sys.k i : ℝ) +
      Sm * (sys.k i : ℝ) + max sys.Bs 0 * (sys.k i : ℝ) + V * (sys.k i : ℝ) + (sys.k i : ℝ) := by
    rw [hC₁]
    ring
  have e2 : -sys.Bs * (sys.k i : ℝ) = -(sys.Bs * (sys.k i : ℝ)) := by ring
  rw [e2] at b2
  rw [← hV]
  linarith [b1.1, b3.2, b4.2]

end Ns

end CycleProductsFactorComplexityAffineWalks
