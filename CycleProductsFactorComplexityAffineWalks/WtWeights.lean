/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Component
public import CycleProductsFactorComplexityAffineWalks.WtGordan
public import CycleProductsFactorComplexityAffineWalks.WtCycles
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Weights from condition (I) (Lemma 1.3)

A rational form of Lemma 1.3, directions (i) ⇒ (ii) and (i) ⇒ (iii): for a finite graph, a vertex
`w` whose component satisfies condition (I) (`CondIOn`), and a finite set `P` containing every prime
divisor of the numerator or denominator of a slope, there are rational weights `x p > 0` on `P` such
that `∑_{p ∈ P} x p * v_p(M(C)) > 0` for every simple cycle `C` of the component, where
`M(C) = a(C)⁻¹` is the inverse slope (`wt_exists_pos_weights`). `wt_exists_weights` is the form with
`x p ≥ 0` that the growth estimate uses. The full equivalence is in `WtCriterion`.

The rows of Gordan's theorem are the valuation vectors `d(C) = (v_p(M(C)))_{p ∈ P}` of the (finitely
many) simple cycles and the unit vectors `e_p`; a Gordan certificate is turned, after clearing denominators, into a multiset of simple cycles
with an integer slope product, contradicting (I).

The written proof takes real weights and then rationalises them; here Gordan's theorem is proved
over `ℚ`, so the weights are rational from the start and no perturbation is needed.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Condition (I) for one component, statement (i) of Lemma 1.3: no nonempty finite multiset of
simple cycles all of whose edges lie in the strongly connected component of `w` has an integer
product of slopes. -/
def CondIOn (G : SlopeGraph.{u, v} V E) (w : V) : Prop :=
  ¬ ∃ S : Multiset (List E), S ≠ 0 ∧
    (∀ C ∈ S, G.IsSimpleCycle C ∧ ∀ e ∈ C, G.InComp w e) ∧
    ∃ z : ℤ, (S.map fun C => (C.map G.slope).prod).prod = (z : ℚ)

/-- The valuation of a slope product is the sum of the valuations of the slopes (slopes are
positive, so no factor vanishes); this is the additivity `d(WW') = d(W) + d(W')` of Section 1.2. -/
theorem wt_padicValRat_list_prod (G : SlopeGraph.{u, v} V E) (p : ℕ) [Fact p.Prime]
    (L : List E) :
    padicValRat p (L.map G.slope).prod = (L.map fun e => padicValRat p (G.slope e)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h1 : G.slope e ≠ 0 := (G.slope_pos e).ne'
    have h2 : (L.map G.slope).prod ≠ 0 :=
      (List.prod_pos fun a ha => by
        obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
        exact G.slope_pos f).ne'
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [padicValRat.mul h1 h2, ih]

/-- A finite product of nonzero rational powers has valuation `∑ m_C v_p(a_C)`; used for the
slope product of the multiset of cycles built from a Gordan certificate. -/
theorem wt_padicValRat_finset_prod {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (m : α → ℕ) (hf : ∀ a ∈ s, f a ≠ 0) :
    padicValRat p (∏ a ∈ s, f a ^ m a) = ∑ a ∈ s, (m a : ℤ) * padicValRat p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (pow_ne_zero _ (hf a (Finset.mem_insert_self a s)))
        (Finset.prod_ne_zero_iff.2 fun b hb => pow_ne_zero _ (hf b (Finset.mem_insert_of_mem hb))),
      padicValRat.pow, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

/-- A rational with nonnegative valuation at every prime is an integer: the step "hence the
product is an integer" in the proof of Lemma 1.3 ((1.1) of the written proof). -/
theorem wt_den_eq_one_of_padicValRat_nonneg (q : ℚ)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : q.den = 1 := by
  by_contra hd
  set p := q.den.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime hd
  have := Fact.mk hpp
  have hpd : p ∣ q.den := Nat.minFac_dvd _
  have hpn : ¬ p ∣ q.num.natAbs := fun h1 =>
    hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced h1 hpd)
  have hv := h p hpp
  rw [padicValRat_def] at hv
  have h0 : padicValInt p q.num = 0 := padicValNat.eq_zero_of_not_dvd hpn
  have h1 : 1 ≤ padicValNat p q.den := one_le_padicValNat_of_dvd q.den_nz hpd
  omega

/-- Clearing denominators in a Gordan certificate (proof of Lemma 1.3): finitely many
nonnegative rationals become natural numbers after multiplication by one positive integer. -/
theorem wt_exists_nat_multiple {α : Type*} (s : Finset α) (y : α → ℚ)
    (hy : ∀ a ∈ s, 0 ≤ y a) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : α → ℕ, ∀ a ∈ s, (m a : ℚ) = D * y a := by
  refine ⟨∏ a ∈ s, (y a).den, Finset.prod_pos fun a _ => (y a).den_pos,
    fun a => (y a).num.toNat * ((∏ b ∈ s, (y b).den) / (y a).den), fun a ha => ?_⟩
  have hdvd : (y a).den ∣ ∏ b ∈ s, (y b).den := Finset.dvd_prod_of_mem _ ha
  have hnum : (((y a).num.toNat : ℕ) : ℚ) = ((y a).num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 (hy a ha))]
  rw [Nat.cast_mul, hnum, Nat.cast_div hdvd (by simp [(y a).den_nz])]
  conv_rhs => rw [← Rat.num_div_den (y a)]
  have : ((y a).den : ℚ) ≠ 0 := by simp [(y a).den_nz]
  field_simp

/-- Slopes only involve primes of `P`: at a prime outside `P` every slope has valuation `0`
(the hypothesis that `P` contains every prime of a slope, Section 1.2). -/
theorem wt_padicValRat_slope_eq_zero (G : SlopeGraph.{u, v} V E) (P : Finset ℕ)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P)
    {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (e : E) : padicValRat p (G.slope e) = 0 := by
  have h1 : ¬ p ∣ (G.slope e).num.natAbs := fun h => hpP (hslope e p hp (Or.inl h))
  have h2 : ¬ p ∣ (G.slope e).den := fun h => hpP (hslope e p hp (Or.inr h))
  rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd h2]
  simp [padicValInt, padicValNat.eq_zero_of_not_dvd h1]

/-- Lemma 1.3, the main step of (i) ⇒ (ii), before denominators are cleared: Gordan's theorem for
the valuation vectors of the simple cycles and the unit vectors. -/
theorem wt_exists_pos_weights [Fintype V] [Fintype E] (G : SlopeGraph.{u, v} V E) (w : V)
    (hI : G.CondIOn w) (P : Finset ℕ)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ∃ x : ℕ → ℚ, (∀ p ∈ P, 0 < x p) ∧ ∀ C : List E, G.IsSimpleCycle C →
      (∀ e ∈ C, G.InComp w e) →
        0 < ∑ p ∈ P, x p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
  classical
  set cyc : Finset (List E) := (wt_finite_simpleCycles (G := G) (G.InComp w)).toFinset with hcyc
  have hmem : ∀ C, C ∈ cyc ↔ G.IsSimpleCycle C ∧ ∀ e ∈ C, G.InComp w e := fun C => by
    simp [hcyc]
  -- the valuation vector `d(C)` of a cycle
  set d : List E → ℕ → ℚ := fun C p => ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ)
    with hd
  let N : List E ⊕ ℕ → P → ℚ :=
    Sum.elim (fun C k => d C k) (fun p k => if (k : ℕ) = p then 1 else 0)
  rcases wt_gordan (cyc.disjSum P) N with ⟨x, hx⟩ | ⟨y, hy0, ⟨i, hi, hyi⟩, hysum⟩
  · -- alternative (i): the weights
    refine ⟨fun p => if h : p ∈ P then x ⟨p, h⟩ else 0, fun p hp => ?_, fun C hC hCw => ?_⟩
    · have := hx (Sum.inr p) (Finset.inr_mem_disjSum.2 hp)
      dsimp only
      rw [dite_eq_left hp]
      refine this.trans_eq ?_
      simp only [N, Sum.elim_inr, dotProduct, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun k _ hk => ite_eq_right fun h => hk (Subtype.ext h))
        (by simp), ite_eq_left rfl]
    · have := hx (Sum.inl C) (Finset.inl_mem_disjSum.2 ((hmem C).2 ⟨hC, hCw⟩))
      refine this.trans_eq ?_
      simp only [N, Sum.elim_inl, dotProduct]
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dite_eq_left k.2, mul_comm]
  · -- alternative (ii) contradicts (I)
    exfalso
    -- the coordinates of the certificate
    have hcoord : ∀ p ∈ P, ∑ C ∈ cyc, y (Sum.inl C) * d C p + y (Sum.inr p) = 0 := by
      intro p hp
      have := congrFun hysum ⟨p, hp⟩
      rw [Finset.sum_apply, Finset.sum_disjSum] at this
      simpa [N, Finset.sum_ite_eq', hp] using this
    -- some cycle has a positive coefficient
    have hpos : ∃ C ∈ cyc, 0 < y (Sum.inl C) := by
      by_contra hne
      push Not at hne
      have hzero : ∀ C ∈ cyc, y (Sum.inl C) = 0 := fun C hC =>
        le_antisymm (hne C hC) (hy0 _ (Finset.inl_mem_disjSum.2 hC))
      rcases Finset.mem_disjSum.1 hi with ⟨C, hC, rfl⟩ | ⟨p, hp, rfl⟩
      · exact (hzero C hC ▸ hyi).false
      · have := hcoord p hp
        rw [Finset.sum_eq_zero fun C hC => by rw [hzero C hC, zero_mul], zero_add] at this
        exact hyi.ne' this
    obtain ⟨C₀, hC₀, hyC₀⟩ := hpos
    obtain ⟨D, hD, m, hm⟩ := wt_exists_nat_multiple cyc (fun C => y (Sum.inl C))
      fun C hC => hy0 _ (Finset.inl_mem_disjSum.2 hC)
    set S : Multiset (List E) := cyc.val.bind fun C => Multiset.replicate (m C) C with hS
    have hSmem : ∀ C ∈ S, C ∈ cyc := fun C hC => by
      obtain ⟨C', hC', hCC'⟩ := Multiset.mem_bind.1 hC
      rw [Multiset.eq_of_mem_replicate hCC']
      exact hC'
    have hmC₀ : m C₀ ≠ 0 := by
      intro h0
      have := hm C₀ hC₀
      rw [h0, Nat.cast_zero] at this
      have : (0 : ℚ) < D * y (Sum.inl C₀) := mul_pos (by exact_mod_cast hD) hyC₀
      linarith
    have hslope_pos : ∀ C : List E, 0 < (C.map G.slope).prod := fun C =>
      List.prod_pos fun a ha => by
        obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
        exact G.slope_pos f
    set q : ℚ := ∏ C ∈ cyc, (C.map G.slope).prod ^ m C with hq
    have hprod : (S.map fun C => (C.map G.slope).prod).prod = q := by
      rw [hS, Multiset.map_bind, Multiset.prod_bind]
      simp only [Multiset.map_replicate, Multiset.prod_replicate]
      rfl
    have hval : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q := by
      intro p hp
      have := Fact.mk hp
      rw [hq, wt_padicValRat_finset_prod p cyc _ m fun C _ => (hslope_pos C).ne']
      by_cases hpP : p ∈ P
      · -- `v_p(q) = - D ∑ y_C d(C)_p = D y_p ≥ 0`
        have h1 := hcoord p hpP
        have h2 : (((∑ C ∈ cyc, (m C : ℤ) * padicValRat p (C.map G.slope).prod : ℤ) : ℚ)) =
            D * y (Sum.inr p) := by
          push_cast
          have : ∑ C ∈ cyc, (m C : ℚ) * (padicValRat p (C.map G.slope).prod : ℚ) =
              - (D * ∑ C ∈ cyc, y (Sum.inl C) * d C p) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun C hC => ?_
            simp only [hd, padicValRat.inv, Int.cast_neg, hm C hC]
            ring
          rw [this]
          linear_combination (-(D : ℚ)) * h1
        have h3 : (0 : ℚ) ≤ D * y (Sum.inr p) :=
          mul_nonneg (by positivity) (hy0 _ (Finset.inr_mem_disjSum.2 hpP))
        rw [← h2] at h3
        exact_mod_cast h3
      · refine (Finset.sum_eq_zero fun C _ => ?_).ge
        rw [wt_padicValRat_list_prod G p C]
        simp [wt_padicValRat_slope_eq_zero G P hslope hp hpP]
    have hden := wt_den_eq_one_of_padicValRat_nonneg q hval
    refine hI ⟨S, ?_, fun C hC => (hmem C).1 (hSmem C hC), q.num, ?_⟩
    · intro h0
      have hC₀S : C₀ ∈ S := Multiset.mem_bind.2 ⟨C₀, hC₀, Multiset.mem_replicate.2 ⟨hmC₀, rfl⟩⟩
      rw [h0] at hC₀S
      exact Multiset.notMem_zero _ hC₀S
    · rw [hprod, Rat.coe_int_num_of_den_eq_one hden]

/-- **Lemma 1.3**, a rational form of (i) ⇒ (iii): under (I), if `P` contains every prime divisor of
the numerator or denominator of a slope, there are rational weights `x p ≥ 0` on `P` with
`∑_{p ∈ P} x p * v_p(M(C)) > 0` for every simple cycle `C` in the component of `w`. -/
theorem wt_exists_weights [Fintype V] [Fintype E] (G : SlopeGraph.{u, v} V E)
    (hI : G.CondI) (w : V) (P : Finset ℕ)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ∃ x : ℕ → ℚ, (∀ p ∈ P, 0 ≤ x p) ∧ ∀ C : List E, G.IsSimpleCycle C →
      (∀ e ∈ C, G.InComp w e) →
        0 < ∑ p ∈ P, x p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
  obtain ⟨x, hx, hxC⟩ := G.wt_exists_pos_weights w (fun ⟨S, h0, hS, hz⟩ =>
    hI ⟨w, S, h0, fun C hC => ⟨(hS C hC).1, fun e he =>
      ⟨((hS C hC).2 e he).1, ((hS C hC).2 e he).2.1⟩⟩, hz⟩) P hslope
  exact ⟨x, fun p hp => (hx p hp).le, hxC⟩

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
