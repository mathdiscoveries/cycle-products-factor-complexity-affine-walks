/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.WtWeights
public import CycleProductsFactorComplexityAffineWalks.WtGrowth
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE

/-!
# Criteria for condition (I) (Lemmas 1.1–1.3 and 1.5)

Results of Section 1 of the written proof that decide condition (I). `G` has finite vertex and edge
types, `w` is a vertex, "the component" is the strongly connected component of `w`, and `P` is a
finite set of primes that contains every prime divisor of the numerator or denominator of a slope.
`d_p(e) = v_p(1 / a_e)` for `p ∈ P`, and `edgeVal` is the weighted sum `λ · d(e)`.

* `gordan_exclusive` and `exists_rat_point` complete Theorem G over `ℚ` and prove Lemma 1.2.
* Lemma 1.1 (`exists_path_cycles`, `path_cycles_bounds`): a walk is, up to the order of its edges, a
  simple path together with simple cycles.
* Lemma 1.3 (`condIOn_tfae`): the component satisfies (I) if and only if it has positive integer
  weights with `λ · d(C) ≥ 1` on its simple cycles, and if and only if it has nonnegative real
  weights with `λ · d(C) > 0` on them. `condI_iff_forall_weights` is its final sentence.
* Lemma 1.5 (`not_int_of_closed`): under (I) the slope of a nonempty closed walk is not an integer.

Remark 1.6 is in `WtCertificates`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

/-! ## Supplements to Section 1.2 -/

/-- Theorem G: the two alternatives of `wt_gordan` exclude each other. -/
theorem gordan_exclusive {ι κ : Type*} [Fintype κ] (s : Finset ι) (N : ι → κ → ℚ) :
    ¬ ((∃ x : κ → ℚ, ∀ i ∈ s, 0 < N i ⬝ᵥ x) ∧
      ∃ y : ι → ℚ, (∀ i ∈ s, 0 ≤ y i) ∧ (∃ i ∈ s, 0 < y i) ∧ ∑ i ∈ s, y i • N i = 0) := by
  rintro ⟨⟨x, hx⟩, y, hy, ⟨j, hj, hyj⟩, hsum⟩
  have h1 : 0 < ∑ i ∈ s, y i * (N i ⬝ᵥ x) :=
    Finset.sum_pos' (fun i hi => mul_nonneg (hy i hi) (hx i hi).le) ⟨j, hj, mul_pos hyj (hx j hj)⟩
  have h2 : (∑ i ∈ s, y i • N i) ⬝ᵥ x = ∑ i ∈ s, y i * (N i ⬝ᵥ x) := by
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  rw [← h2, hsum, zero_dotProduct] at h1
  exact h1.false

/-- **Lemma 1.2**: if rational rows `N i`, `i ∈ s`, have a real combination `∑ y i • N i = 0` with
`y ≥ 0` and `∑ y i = 1`, they have a rational one. Here it follows from Gordan's theorem over
`ℚ`. -/
theorem exists_rat_point {ι κ : Type*} [Fintype κ] (s : Finset ι) (N : ι → κ → ℚ)
    (h : ∃ y : ι → ℝ, (∀ i ∈ s, 0 ≤ y i) ∧ ∑ i ∈ s, y i = 1 ∧
      ∀ k, ∑ i ∈ s, y i * (N i k : ℝ) = 0) :
    ∃ y : ι → ℚ, (∀ i ∈ s, 0 ≤ y i) ∧ ∑ i ∈ s, y i = 1 ∧ ∀ k, ∑ i ∈ s, y i * N i k = 0 := by
  obtain ⟨y, hy, hy1, hyN⟩ := h
  rcases wt_gordan s N with ⟨x, hx⟩ | ⟨z, hz, ⟨j, hj, hzj⟩, hsum⟩
  · exfalso
    have hpos : ∃ i ∈ s, 0 < y i := by
      by_contra hne
      push Not at hne
      have : ∑ i ∈ s, y i ≤ 0 := Finset.sum_nonpos hne
      linarith
    obtain ⟨j, hj, hyj⟩ := hpos
    have hxR : ∀ i ∈ s, (0 : ℝ) < ((N i ⬝ᵥ x : ℚ) : ℝ) := fun i hi => by exact_mod_cast hx i hi
    have h1 : 0 < ∑ i ∈ s, y i * ((N i ⬝ᵥ x : ℚ) : ℝ) :=
      Finset.sum_pos' (fun i hi => mul_nonneg (hy i hi) (hxR i hi).le)
        ⟨j, hj, mul_pos hyj (hxR j hj)⟩
    have h2 : ∑ i ∈ s, y i * ((N i ⬝ᵥ x : ℚ) : ℝ) =
        ∑ k, (∑ i ∈ s, y i * (N i k : ℝ)) * (x k : ℝ) := by
      simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    simp [hyN] at h1
  · have hZ : 0 < ∑ i ∈ s, z i := Finset.sum_pos' hz ⟨j, hj, hzj⟩
    refine ⟨fun i => z i / ∑ i ∈ s, z i, fun i hi => div_nonneg (hz i hi) hZ.le, ?_, fun k => ?_⟩
    · rw [← Finset.sum_div]
      exact div_self hZ.ne'
    · have h1 := congrFun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, h1, zero_div]

namespace SlopeGraph

variable {V : Type u} {E : Type v} {G : SlopeGraph.{u, v} V E}

/-! ## Walks in a component -/

/-- A walk whose start is reachable from `w` and whose end reaches `w` stays in the component. -/
theorem WalkFrom.inComp {w x y : V} {L : List E} (hL : G.WalkFrom x y L) (hx : G.Reach w x)
    (hy : G.Reach y w) : G.Reach x w ∧ ∀ e ∈ L, G.InComp w e := by
  induction L generalizing x with
  | nil => exact ⟨by rw [walkFrom_nil.1 hL]; exact hy, by simp⟩
  | cons e L ih =>
    obtain ⟨hex, hL'⟩ := hL
    have hstep : G.Reach x (G.tgt e) := Relation.ReflTransGen.single ⟨e, hex, rfl⟩
    have ht : G.Reach w (G.tgt e) := hx.trans hstep
    obtain ⟨h1, h2⟩ := ih hL' ht
    have hxw : G.Reach x w := hstep.trans h1
    refine ⟨hxw, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨by rw [hex]; exact hx, by rw [hex]; exact hxw, ht, h1⟩
    · exact h2 f hf

/-- For a simple cycle, "every source lies in the component" (the form in `CondI`) and "both ends of
every edge lie in the component" (the form in `CondIOn`) agree. -/
theorem IsSimpleCycle.inComp {w : V} {C : List E} (hC : G.IsSimpleCycle C)
    (h : ∀ e ∈ C, G.Reach w (G.src e) ∧ G.Reach (G.src e) w) : ∀ e ∈ C, G.InComp w e := by
  obtain ⟨e, Q, hCe, hW⟩ := hC.walkFrom
  have he := h e (by rw [hCe]; simp)
  exact (hW.inComp he.1 he.2).2

/-- Condition (I) is the conjunction of its forms for the single components. -/
theorem condI_iff_forall_condIOn : G.CondI ↔ ∀ w, G.CondIOn w := by
  constructor
  · rintro hI w ⟨S, h0, hS, hz⟩
    exact hI ⟨w, S, h0, fun C hC => ⟨(hS C hC).1, fun e he =>
      ⟨((hS C hC).2 e he).1, ((hS C hC).2 e he).2.1⟩⟩, hz⟩
  · rintro h ⟨w, S, h0, hS, hz⟩
    exact h w ⟨S, h0, fun C hC => ⟨(hS C hC).1, (hS C hC).1.inComp (hS C hC).2⟩, hz⟩

/-! ## Lemma 1.1 -/

/-- **Lemma 1.1.** For every walk `W` from `x` to `y` there are a simple path `Q` from `x` to `y`
(its vertices, the sources of its edges and `y`, are pairwise distinct) and a list `Cs` of simple
cycles such that `W` is a permutation of `Q` followed by the cycles, as a list of edges. -/
theorem exists_path_cycles {x y : V} {W : List E} (hW : G.WalkFrom x y W) :
    ∃ (Q : List E) (Cs : List (List E)), G.WalkFrom x y Q ∧ (Q.map G.src ++ [y]).Nodup ∧
      (∀ C ∈ Cs, G.IsSimpleCycle C) ∧ W.Perm (Q ++ Cs.flatten) := by
  classical
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | _ L ih =>
    by_cases hnd : (W.map G.src ++ [y]).Nodup
    · exact ⟨W, [], hW, hnd, by simp, by simp⟩
    · -- a simple cycle `C` in `W`
      obtain ⟨W₁, C, W₂, hEq, hC, hW'⟩ : ∃ W₁ C W₂ : List E, W = W₁ ++ C ++ W₂ ∧
          G.IsSimpleCycle C ∧ G.WalkFrom x y (W₁ ++ W₂) := by
        by_cases hs : (W.map G.src).Nodup
        · have hmem : y ∈ W.map G.src := by
            by_contra hm
            refine hnd (List.nodup_append.2 ⟨hs, by simp, ?_⟩)
            rintro a ha b hb rfl
            exact hm (List.mem_singleton.1 hb ▸ ha)
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
          rw [List.length_map] at hk
          rw [List.getElem_map] at hkeq
          have hW2 := hW
          rw [← List.take_append_drop k W] at hW2
          obtain ⟨m, h1, h2⟩ := wt_walkFrom_append_iff.1 hW2
          have hm : m = y := by
            have h3 := h2
            rw [List.drop_eq_getElem_cons hk] at h3
            rw [← h3.1, hkeq]
          subst hm
          refine ⟨W.take k, W.drop k, [], by simp, ?_, by simpa using h1⟩
          refine wt_isSimpleCycle_of_walkFrom h2 ?_ ?_
          · intro h0
            have := congrArg List.length h0
            simp at this
            omega
          · rw [List.map_drop]
            exact (List.drop_sublist k _).nodup hs
        · obtain ⟨W₁, C, W₂, z, hEq, hC, h1, h2⟩ := wt_exists_cycle_of_not_nodup hW hs
          exact ⟨W₁, C, W₂, hEq, hC, h1.append h2⟩
      have hCpos : 0 < C.length := List.length_pos_iff.2 hC.1
      obtain ⟨Q, Cs, hQ, hQn, hCs, hperm⟩ := ih (W₁ ++ W₂).length (by
        rw [← hlen, hEq]; simp only [List.length_append]; omega) hW' rfl
      refine ⟨Q, C :: Cs, hQ, hQn, fun D hD => ?_, ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact hC
        · exact hCs D hD
      · rw [hEq, List.perm_iff_count]
        intro e
        have := hperm.count_eq e
        simp only [List.count_append, List.flatten_cons] at this ⊢
        omega

/-- The numerical part of Lemma 1.1, for the decomposition of `exists_path_cycles`. The lemma is the
case where `H` is the set of all vertices, or the vertex set of a component that contains `W`. -/
theorem path_cycles_bounds {y : V} {W Q : List E} {Cs : List (List E)} (H : Finset V)
    (hH : ∀ e ∈ W, G.src e ∈ H) (hy : y ∈ H)
    (hQn : (Q.map G.src ++ [y]).Nodup) (hCs : ∀ C ∈ Cs, G.IsSimpleCycle C)
    (hperm : W.Perm (Q ++ Cs.flatten)) :
    (W.map G.slope).prod = (Q.map G.slope).prod * (Cs.map fun C => (C.map G.slope).prod).prod ∧
      W.length = Q.length + (Cs.map List.length).sum ∧ Q.length + 1 ≤ H.card ∧
      (∀ C ∈ Cs, C.length ≤ H.card) ∧ W.length + 1 ≤ H.card + Cs.length * H.card := by
  classical
  have hcard : ∀ l : List V, l.Nodup → (∀ v ∈ l, v ∈ H) → l.length ≤ H.card := fun l hl h => by
    rw [← List.toFinset_card_of_nodup hl]
    exact Finset.card_le_card fun v hv => h v (List.mem_toFinset.1 hv)
  have h1 : (W.map G.slope).prod =
      (Q.map G.slope).prod * (Cs.map fun C => (C.map G.slope).prod).prod := by
    rw [(hperm.map _).prod_eq, List.map_append, List.prod_append, List.map_flatten,
      List.prod_flatten, List.map_map]
    rfl
  have h2 : W.length = Q.length + (Cs.map List.length).sum := by
    rw [hperm.length_eq, List.length_append, List.length_flatten]
  have h3 : Q.length + 1 ≤ H.card := by
    have := hcard _ hQn fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
        exact hH e (hperm.mem_iff.2 (List.mem_append_left _ he))
      · rw [List.mem_singleton.1 hv]; exact hy
    simpa using this
  have h4 : ∀ C ∈ Cs, C.length ≤ H.card := fun C hC => by
    have := hcard _ (hCs C hC).2.2.1 fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
      exact hH e (hperm.mem_iff.2 (List.mem_append_right _ (List.mem_flatten.2 ⟨C, hC, he⟩)))
    simpa using this
  have h5 : (Cs.map List.length).sum ≤ Cs.length * H.card := by
    have := List.sum_le_length_nsmul (Cs.map List.length) H.card (by simpa using h4)
    simpa using this
  exact ⟨h1, h2, h3, h4, by omega⟩

/-- Lemma 1.1 for a closed walk: the simple path is empty. -/
theorem exists_cycles_of_closed {x : V} {W : List E} (hW : G.WalkFrom x x W) :
    ∃ Cs : List (List E), (∀ C ∈ Cs, G.IsSimpleCycle C) ∧ W.Perm Cs.flatten := by
  obtain ⟨Q, Cs, hQ, hQn, hCs, hperm⟩ := exists_path_cycles hW
  cases Q with
  | nil => exact ⟨Cs, hCs, by simpa using hperm⟩
  | cons e Q =>
    exfalso
    rw [List.map_cons, hQ.1] at hQn
    simp at hQn

/-- **Lemma 1.5**: under (I), the slope of a nonempty closed walk is not an integer. -/
theorem not_int_of_closed (hI : G.CondI) {x : V} {W : List E} (hW : G.WalkFrom x x W)
    (hne : W ≠ []) : ¬ ∃ z : ℤ, (W.map G.slope).prod = (z : ℚ) := by
  rintro ⟨z, hz⟩
  obtain ⟨Cs, hCs, hperm⟩ := exists_cycles_of_closed hW
  refine condI_iff_forall_condIOn.1 hI x ⟨(Cs : Multiset (List E)), ?_, fun C hC => ?_, z, ?_⟩
  · intro h0
    rw [Multiset.coe_eq_zero] at h0
    subst h0
    exact hne (by simpa using hperm)
  · have hC' : C ∈ Cs := by simpa using hC
    refine ⟨hCs C hC', fun e he => ?_⟩
    refine (hW.inComp Relation.ReflTransGen.refl Relation.ReflTransGen.refl).2 e ?_
    exact hperm.mem_iff.2 (List.mem_flatten.2 ⟨C, hC', he⟩)
  · rw [← hz, (hperm.map _).prod_eq, List.map_flatten, List.prod_flatten, List.map_map]
    simp [Function.comp_def]

/-! ## Valuations of slope products -/

/-- The weighted valuation `λ · d(e) = ∑_{p ∈ P} λ_p v_p(1 / a_e)` of an edge (Section 1.2). -/
def edgeVal {K : Type*} [Ring K] (G : SlopeGraph.{u, v} V E) (P : Finset ℕ) (lam : ℕ → K)
    (e : E) : K :=
  ∑ p ∈ P, lam p * ((padicValRat p (G.slope e)⁻¹ : ℤ) : K)

/-- Slope products are positive. -/
theorem prod_slope_pos (G : SlopeGraph.{u, v} V E) (L : List E) : 0 < (L.map G.slope).prod :=
  List.prod_pos fun a ha => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha
    exact G.slope_pos f

/-- Section 1.2: `d(W)` is the sum of the vectors `d(e)` over the edges of `W`, after pairing with
`λ`. -/
theorem sum_edgeVal {K : Type*} [CommRing K] (G : SlopeGraph.{u, v} V E) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (lam : ℕ → K) (L : List E) :
    ∑ p ∈ P, lam p * ((padicValRat p ((L.map G.slope).prod)⁻¹ : ℤ) : K) =
      (L.map (G.edgeVal P lam)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons (f := G.edgeVal P lam), List.sum_cons, ← ih, edgeVal,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Fact.mk (hP p hp)
    rw [List.map_cons, List.prod_cons, mul_inv,
      padicValRat.mul (inv_ne_zero (G.slope_pos e).ne') (inv_ne_zero (G.prod_slope_pos L).ne')]
    push_cast
    ring

/-- (1.1) of Section 1.2, for the product of the slopes of a list of edges: it is an integer if and
only if `d_p ≤ 0` for the sum of its vectors `d(e)`, at every `p ∈ P`. -/
theorem prod_int_iff (G : SlopeGraph.{u, v} V E) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P)
    (L : List E) : (∃ z : ℤ, (L.map G.slope).prod = (z : ℚ)) ↔
      ∀ p ∈ P, (L.map fun e => padicValRat p (G.slope e)⁻¹).sum ≤ 0 := by
  have hneg : ∀ p, p.Prime → (L.map fun e => padicValRat p (G.slope e)⁻¹).sum =
      -padicValRat p (L.map G.slope).prod := by
    intro p hp
    have := Fact.mk hp
    rw [wt_padicValRat_list_prod G p L]
    simp only [padicValRat.inv]
    induction L with
    | nil => simp
    | cons e L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  constructor
  · rintro ⟨z, hz⟩ p hp
    rw [hneg p (hP p hp), hz, padicValRat.of_int]
    omega
  · intro h
    have hden : ((L.map G.slope).prod).den = 1 := by
      refine wt_den_eq_one_of_padicValRat_nonneg _ fun p hp => ?_
      by_cases hpP : p ∈ P
      · have := h p hpP
        rw [hneg p hp] at this
        omega
      · have := Fact.mk hp
        rw [wt_padicValRat_list_prod G p L]
        simp [wt_padicValRat_slope_eq_zero G P hslope hp hpP]
    exact ⟨_, (Rat.coe_int_num_of_den_eq_one hden).symm⟩

/-- A multiset of cycles and the list of all their edges have the same slope product. -/
theorem exists_list_of_multiset (G : SlopeGraph.{u, v} V E) (S : Multiset (List E)) :
    ∃ Cs : List (List E), (Cs : Multiset (List E)) = S ∧
      (S.map fun C => (C.map G.slope).prod).prod = (Cs.flatten.map G.slope).prod := by
  obtain ⟨Cs, rfl⟩ := Quot.exists_rep S
  refine ⟨Cs, rfl, ?_⟩
  rw [List.map_flatten, List.prod_flatten, List.map_map]
  change ((Cs : Multiset (List E)).map _).prod = _
  simp [Function.comp_def]

/-! ## Lemma 1.3 -/

section Finite

variable [Fintype V] [Fintype E]

/-- Lemma 1.3, (i) ⇒ (ii): clearing denominators in the rational weights. -/
theorem exists_int_weights (G : SlopeGraph.{u, v} V E) {w : V} (hI : G.CondIOn w) {P : Finset ℕ}
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ∃ lam : ℕ → ℤ, (∀ p ∈ P, 0 < lam p) ∧ ∀ C : List E, G.IsSimpleCycle C →
      (∀ e ∈ C, G.InComp w e) →
        1 ≤ ∑ p ∈ P, lam p * padicValRat p ((C.map G.slope).prod)⁻¹ := by
  obtain ⟨x, hx, hxC⟩ := G.wt_exists_pos_weights w hI P hslope
  obtain ⟨D, hD, m, hm⟩ := wt_exists_nat_multiple P x fun p hp => (hx p hp).le
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  refine ⟨fun p => m p, fun p hp => ?_, fun C hC hCw => ?_⟩
  · have : (0 : ℚ) < m p := by rw [hm p hp]; exact mul_pos hDq (hx p hp)
    exact Int.natCast_pos.2 (by exact_mod_cast this)
  · have h1 : (((∑ p ∈ P, (m p : ℤ) * padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ)) : ℚ) =
        D * ∑ p ∈ P, x p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hm p hp]
      ring
    have h2 := mul_pos hDq (hxC C hC hCw)
    rw [← h1] at h2
    have h3 : 0 < ∑ p ∈ P, (m p : ℤ) * padicValRat p ((C.map G.slope).prod)⁻¹ := by
      exact_mod_cast h2
    exact h3

omit [Fintype V] [Fintype E] in
/-- Lemma 1.3, (iii) ⇒ (i). -/
theorem condIOn_of_weights (G : SlopeGraph.{u, v} V E) {w : V} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P)
    {lam : ℕ → ℝ} (hlam : ∀ p ∈ P, 0 ≤ lam p)
    (h : ∀ C : List E, G.IsSimpleCycle C → (∀ e ∈ C, G.InComp w e) →
      0 < ∑ p ∈ P, lam p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℝ)) :
    G.CondIOn w := by
  rintro ⟨S, h0, hS, hz⟩
  obtain ⟨Cs, rfl, hprod⟩ := G.exists_list_of_multiset S
  rw [hprod] at hz
  have hle := (G.prod_int_iff hP hslope _).1 hz
  -- the total weight is `≤ 0`
  have h1 : (Cs.flatten.map (G.edgeVal P lam)).sum ≤ 0 := by
    rw [← G.sum_edgeVal hP]
    refine Finset.sum_nonpos fun p hp => mul_nonpos_of_nonneg_of_nonpos (hlam p hp) ?_
    have hv : padicValRat p ((Cs.flatten.map G.slope).prod)⁻¹ =
        (Cs.flatten.map fun e => padicValRat p (G.slope e)⁻¹).sum := by
      have := G.sum_edgeVal (K := ℤ) (P := {p}) (by simpa using hP p hp) (fun _ => 1) Cs.flatten
      simp only [Finset.sum_singleton, one_mul, Int.cast_id] at this
      rw [this]
      congr 2
      funext e
      simp [edgeVal]
    rw [hv]
    exact_mod_cast hle p hp
  -- and `> 0`
  have h2 : ∀ C ∈ Cs, 0 < (C.map (G.edgeVal P lam)).sum := fun C hC => by
    rw [← G.sum_edgeVal hP]
    exact h C (hS C (by simpa using hC)).1 (hS C (by simpa using hC)).2
  have h3 : 0 < (Cs.map fun C => (C.map (G.edgeVal P lam)).sum).sum := by
    refine List.sum_pos _ (by simpa using h2) ?_
    intro hnil
    exact h0 (by simpa using hnil)
  rw [List.map_flatten, List.sum_flatten, List.map_map] at h1
  exact absurd h1 (not_le.2 h3)

/-- **Lemma 1.3**: for the component of `w` and a finite set `P` of primes that contains every prime
divisor of the numerator or denominator of a slope, the following are equivalent. (i) No nonempty
multiset of its simple cycles has an integer product of slopes. (ii) There are positive integer
weights `λ_p`, `p ∈ P`, with `λ · d(C) ≥ 1` for each of its simple cycles `C`. (iii) There are
nonnegative real weights with `λ · d(C) > 0` for each of them. Here `d(C)_p = v_p(1 / a(C))`. -/
theorem condIOn_tfae (G : SlopeGraph.{u, v} V E) (w : V) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    List.TFAE [G.CondIOn w,
      ∃ lam : ℕ → ℤ, (∀ p ∈ P, 0 < lam p) ∧ ∀ C : List E, G.IsSimpleCycle C →
        (∀ e ∈ C, G.InComp w e) →
          1 ≤ ∑ p ∈ P, lam p * padicValRat p ((C.map G.slope).prod)⁻¹,
      ∃ lam : ℕ → ℝ, (∀ p ∈ P, 0 ≤ lam p) ∧ ∀ C : List E, G.IsSimpleCycle C →
        (∀ e ∈ C, G.InComp w e) →
          0 < ∑ p ∈ P, lam p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℝ)] := by
  tfae_have 1 → 2 := fun hI => G.exists_int_weights hI hslope
  tfae_have 2 → 3 := by
    rintro ⟨lam, h1, h2⟩
    refine ⟨fun p => lam p, fun p hp => Int.cast_nonneg (h1 p hp).le, fun C hC hCw => ?_⟩
    have := h2 C hC hCw
    have h3 : (1 : ℝ) ≤ ((∑ p ∈ P, lam p * padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h3
    linarith
  tfae_have 3 → 1 := by
    rintro ⟨lam, h1, h2⟩
    exact G.condIOn_of_weights hP hslope h1 h2
  tfae_finish

/-- The final sentence of Lemma 1.3: (I) holds if and only if every component has positive integer
weights with `λ · d(C) ≥ 1` on its simple cycles. -/
theorem condI_iff_forall_weights (G : SlopeGraph.{u, v} V E) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    G.CondI ↔ ∀ w, ∃ lam : ℕ → ℤ, (∀ p ∈ P, 0 < lam p) ∧ ∀ C : List E, G.IsSimpleCycle C →
      (∀ e ∈ C, G.InComp w e) →
        1 ≤ ∑ p ∈ P, lam p * padicValRat p ((C.map G.slope).prod)⁻¹ :=
  condI_iff_forall_condIOn.trans
    (forall_congr' fun w => (G.condIOn_tfae w hP hslope).out 1 2)

end Finite

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
