/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.WtCriterion
public import Mathlib.Algebra.BigOperators.Field

/-!
# Edge certificates for condition (I) (Remark 1.6)

`G` has finite vertex and edge types, `w` is a vertex, "the component" is the strongly connected
component of `w`, and `P` is a finite set of primes that contains every prime divisor of the
numerator or denominator of a slope. `λ · d(e) = ∑_{p ∈ P} λ_p v_p(1 / a_e)` is `edgeVal`.

* `HasPotential`: positive rational weights `λ_p`, `p ∈ P`, and a rational potential `φ` on the
  vertices with `λ · d(e) + φ(src e) - φ(tgt e) ≥ 1` for every edge `e` of the component.
  `condIOn_iff_hasPotential`: they exist if and only if the component satisfies (I).
* `IsCirculation`: a function on the edges that vanishes off the component and whose inflow equals
  its outflow at every vertex. `exists_cycles_of_circulation`: a circulation with values in `ℕ` is
  the sum of a multiset of simple cycles of the component.
  `not_condIOn_iff_exists_circulation`: the component fails (I) if and only if some nonzero
  circulation `f` with values in `ℕ` has `∑_e f(e) d_p(e) ≤ 0` for every `p ∈ P`.
* `potential_xor_circulation`: exactly one of the two rational linear programs is feasible, the
  weights with a potential or a nonnegative circulation `f` with `∑_e f(e) = 1` and
  `∑_e f(e) d_p(e) ≤ 0` for every `p ∈ P`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-! ## Weights with a potential -/

/-- Weights with a potential (Remark 1.6): rationals `λ_p > 0`, `p ∈ P`, and `φ : V → ℚ` with
`λ · d(e) + φ(src e) - φ(tgt e) ≥ 1` for every edge `e` of the component of `w`. -/
def HasPotential (G : SlopeGraph.{u, v} V E) (w : V) (P : Finset ℕ) : Prop :=
  ∃ (lam : ℕ → ℚ) (φ : V → ℚ), (∀ p ∈ P, 0 < lam p) ∧
    ∀ e, G.InComp w e → 1 ≤ G.edgeVal P lam e + φ (G.src e) - φ (G.tgt e)

variable {G : SlopeGraph.{u, v} V E}

/-- Summing the potential inequalities of Remark 1.6 along a walk: the potentials telescope. -/
theorem length_le_of_potential {P : Finset ℕ} {lam : ℕ → ℚ} {φ : V → ℚ} {w x y : V} {L : List E}
    (h : ∀ e, G.InComp w e → 1 ≤ G.edgeVal P lam e + φ (G.src e) - φ (G.tgt e))
    (hL : G.WalkFrom x y L) (hLw : ∀ e ∈ L, G.InComp w e) :
    (L.length : ℚ) ≤ (L.map (G.edgeVal P lam)).sum + φ x - φ y := by
  induction L generalizing x with
  | nil => simp [walkFrom_nil.1 hL]
  | cons e L ih =>
    have h1 := ih hL.2 fun f hf => hLw f (by simp [hf])
    have h2 := h e (hLw e (by simp))
    rw [hL.1] at h2
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith

/-- Remark 1.6: when every simple cycle of the component has `ω`-weight at least `0`, erasing cycles
from a walk in the component leaves a walk with the same ends, at most `|V|` edges and no larger
weight. The minimum defining the potential is therefore attained. -/
theorem exists_short_walk [Fintype V] {w x y : V} (ω : E → ℚ)
    (hω : ∀ C, G.IsSimpleCycle C → (∀ e ∈ C, G.InComp w e) → 0 ≤ (C.map ω).sum) {L : List E}
    (hL : G.WalkFrom x y L) (hLw : ∀ e ∈ L, G.InComp w e) :
    ∃ Q, G.WalkFrom x y Q ∧ (∀ e ∈ Q, G.InComp w e) ∧ Q.length ≤ Fintype.card V ∧
      (Q.map ω).sum ≤ (L.map ω).sum := by
  obtain ⟨Q, Cs, hQ, hQn, hCs, hperm⟩ := exists_path_cycles hL
  refine ⟨Q, hQ, fun e he => hLw e (hperm.mem_iff.2 (by simp [he])), ?_, ?_⟩
  · have : Q.length + 1 ≤ Fintype.card V := by simpa using hQn.length_le_card
    omega
  · rw [(hperm.map ω).sum_eq, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
      List.map_map]
    have : 0 ≤ (Cs.map (List.sum ∘ List.map ω)).sum := by
      refine List.sum_nonneg fun a ha => ?_
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ha
      exact hω C (hCs C hC) fun e he =>
        hLw e (hperm.mem_iff.2 (List.mem_append_right _ (List.mem_flatten.2 ⟨C, hC, he⟩)))
    linarith

/-- Remark 1.6, first part: the component of `w` satisfies (I) if and only if it has weights with a
potential. -/
theorem condIOn_iff_hasPotential [Fintype V] [Fintype E] (G : SlopeGraph.{u, v} V E) (w : V)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    G.CondIOn w ↔ G.HasPotential w P := by
  classical
  constructor
  · intro hI
    obtain ⟨lam', hpos, hcyc⟩ := G.exists_int_weights hI hslope
    set h : ℚ := (Fintype.card V : ℚ) with hh
    have hh0 : 0 < h := by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨w⟩
      rw [hh]
      exact_mod_cast this
    set lam : ℕ → ℚ := fun p => h * lam' p with hlam
    set ω : E → ℚ := fun e => G.edgeVal P lam e - 1 with hω
    have hωsum : ∀ L : List E, (L.map ω).sum = (L.map (G.edgeVal P lam)).sum - L.length := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, List.length_cons, hω]
        push_cast
        ring
    have hωC : ∀ C, G.IsSimpleCycle C → (∀ e ∈ C, G.InComp w e) → 0 ≤ (C.map ω).sum := by
      intro C hC hCw
      have h1 := hcyc C hC hCw
      have h2 : (1 : ℚ) ≤ ((∑ p ∈ P, lam' p * padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h2
      have h3 : (C.length : ℚ) ≤ h := by rw [hh]; exact_mod_cast hC.wt_length_le
      rw [hωsum, ← G.sum_edgeVal hP]
      have h4 : ∑ p ∈ P, lam p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) =
          h * ∑ p ∈ P, (lam' p : ℚ) * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [hlam]; ring
      rw [h4]
      nlinarith
    -- the potential: the least weight of a walk from `w`
    have hφ : ∀ v : V, ∃ r : ℚ, G.Reach w v ∧ G.Reach v w →
        (∃ L, G.WalkFrom w v L ∧ (∀ e ∈ L, G.InComp w e) ∧ (L.map ω).sum = r) ∧
          ∀ L, G.WalkFrom w v L → (∀ e ∈ L, G.InComp w e) → r ≤ (L.map ω).sum := by
      intro v
      by_cases hv : G.Reach w v ∧ G.Reach v w
      · set A : Set (List E) := {L | G.WalkFrom w v L ∧ (∀ e ∈ L, G.InComp w e) ∧
          L.length ≤ Fintype.card V} with hA
        have hAfin : A.Finite :=
          (List.finite_length_le E (Fintype.card V)).subset fun L hL => hL.2.2
        have hAne : A.Nonempty := by
          obtain ⟨L, hL⟩ := hv.1.exists_walkFrom
          obtain ⟨Q, h1, h2, h3, -⟩ := exists_short_walk ω hωC hL
            (hL.inComp Relation.ReflTransGen.refl hv.2).2
          exact ⟨Q, h1, h2, h3⟩
        obtain ⟨L₀, hL₀, hmin⟩ := Set.exists_min_image A (fun L => (L.map ω).sum) hAfin hAne
        refine ⟨(L₀.map ω).sum, fun _ => ⟨⟨L₀, hL₀.1, hL₀.2.1, rfl⟩, fun L hL hLw => ?_⟩⟩
        obtain ⟨Q, h1, h2, h3, h4⟩ := exists_short_walk ω hωC hL hLw
        exact (hmin Q ⟨h1, h2, h3⟩).trans h4
      · exact ⟨0, fun h => absurd h hv⟩
    choose φ hφ using hφ
    refine ⟨lam, φ, fun p hp => mul_pos hh0 (by exact_mod_cast hpos p hp), fun e he => ?_⟩
    obtain ⟨⟨L, hL, hLw, hLs⟩, -⟩ := hφ (G.src e) ⟨he.1, he.2.1⟩
    have h1 := (hφ (G.tgt e) ⟨he.2.2.1, he.2.2.2⟩).2 (L ++ [e]) (hL.append ⟨rfl, rfl⟩) (by
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact hLw f hf
      · rw [List.mem_singleton.1 hf]; exact he)
    rw [List.map_append, List.sum_append, hLs] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hω] at h1
    linarith
  · rintro ⟨lam, φ, hpos, hφ⟩
    refine G.condIOn_of_weights hP hslope (lam := fun p => (lam p : ℝ))
      (fun p hp => Rat.cast_nonneg.2 (hpos p hp).le) fun C hC hCw => ?_
    obtain ⟨e, Q, hCe, hW⟩ := hC.walkFrom
    have h1 := length_le_of_potential hφ hW hCw
    rw [← G.sum_edgeVal hP] at h1
    have h2 : (1 : ℚ) ≤ C.length := by rw [hCe]; simp
    have h3 : (0 : ℚ) < ∑ p ∈ P, lam p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) := by
      linarith
    have h4 : (0 : ℝ) < ((∑ p ∈ P, lam p * ((padicValRat p ((C.map G.slope).prod)⁻¹ : ℤ) : ℚ) :
        ℚ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    exact h4

/-! ## Circulations -/

/-- A circulation on the component of `w` (Remark 1.6): `f` vanishes on the edges outside the
component, and at every vertex the sum of `f` over the outgoing edges equals the sum over the
incoming edges. -/
def IsCirculation {K : Type*} [AddCommMonoid K] [Fintype E] [DecidableEq V]
    (G : SlopeGraph.{u, v} V E) (w : V) (f : E → K) : Prop :=
  (∀ e, f e ≠ 0 → G.InComp w e) ∧
    ∀ x, ∑ e with G.src e = x, f e = ∑ e with G.tgt e = x, f e

section Circulation

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Counting the edges of a list by a property of the edge. -/
theorem sum_count_filter (L : List E) (q : E → Prop) [DecidablePred q] :
    ∑ e with q e, L.count e = L.countP fun e => decide (q e) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.countP_cons]
    congr 1
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [Finset.sum_ite_eq]
    simp

omit [Fintype E] [DecidableEq E] in
/-- At every vertex a walk leaves as often as it enters, up to its two ends; hence a closed walk
gives a circulation (Remark 1.6). -/
theorem countP_src_tgt {x y : V} {L : List E} (hL : G.WalkFrom x y L) (z : V) :
    L.countP (fun e => decide (G.src e = z)) + (if y = z then 1 else 0) =
      L.countP (fun e => decide (G.tgt e = z)) + (if x = z then 1 else 0) := by
  induction L generalizing x with
  | nil => simp [walkFrom_nil.1 hL]
  | cons e L ih =>
    have h1 := ih hL.2
    simp only [List.countP_cons, decide_eq_true_eq, hL.1]
    omega

/-- Remark 1.6: the edge counts of a closed walk are balanced at every vertex. -/
theorem sum_count_closed {x : V} {L : List E} (hL : G.WalkFrom x x L) (z : V) :
    ∑ e with G.src e = z, L.count e = ∑ e with G.tgt e = z, L.count e := by
  have := countP_src_tgt hL z
  rw [sum_count_filter, sum_count_filter]
  omega

omit [DecidableEq E] in
/-- Remark 1.6: following edges of positive flow backwards gives walks of every length. -/
theorem exists_walk_in_support {f : E → ℕ}
    (hf : ∀ x, ∑ e with G.src e = x, f e = ∑ e with G.tgt e = x, f e) {e₀ : E} (he₀ : f e₀ ≠ 0)
    (n : ℕ) : ∃ (e : E) (L : List E), G.IsWalk (e :: L) ∧ L.length = n ∧
      ∀ e' ∈ e :: L, f e' ≠ 0 := by
  induction n with
  | zero => exact ⟨e₀, [], List.isChain_singleton _, rfl, by simpa using he₀⟩
  | succ n ih =>
    obtain ⟨e, L, hW, hlen, hpos⟩ := ih
    have h1 : 0 < ∑ e' with G.tgt e' = G.src e, f e' := by
      rw [← hf]
      refine lt_of_lt_of_le (Nat.pos_of_ne_zero (hpos e (by simp))) ?_
      exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (by simp)
    obtain ⟨e', he', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    refine ⟨e', e :: L, List.isChain_cons_cons.2 ⟨(Finset.mem_filter.1 he').2, hW⟩,
      by simp [hlen], fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hne
    · exact hpos a ha

/-- Remark 1.6: a circulation with values in `ℕ` is the sum of the edge counts of a list of simple
cycles of the component. The proof subtracts one simple cycle in the support at a time. -/
theorem exists_cycles_of_circulation [Fintype V] {w : V} {f : E → ℕ} (hf : G.IsCirculation w f) :
    ∃ Cs : List (List E), (∀ C ∈ Cs, G.IsSimpleCycle C ∧ ∀ e ∈ C, G.InComp w e) ∧
      ∀ e, f e = Cs.flatten.count e := by
  induction hN : ∑ e, f e using Nat.strong_induction_on generalizing f with
  | _ N ih =>
    by_cases h0 : ∀ e, f e = 0
    · exact ⟨[], by simp, by simpa using h0⟩
    · push Not at h0
      obtain ⟨e₀, he₀⟩ := h0
      obtain ⟨e, L, hW, hlen, hpos⟩ := exists_walk_in_support hf.2 he₀ (Fintype.card V)
      obtain ⟨W₁, C, W₂, hEq, hC, -⟩ := wt_exists_cycle_split hW (by simp [hlen])
      have hCf : ∀ a ∈ C, f a ≠ 0 := fun a ha => hpos a (by rw [hEq]; simp [ha])
      have hle : ∀ a, C.count a ≤ f a := by
        intro a
        by_cases ha : a ∈ C
        · have h1 : C.count a ≤ 1 := List.nodup_iff_count_le_one.1 (List.Nodup.of_map _ hC.2.2.1) a
          have := hCf a ha
          omega
        · rw [List.count_eq_zero_of_not_mem ha]
          exact Nat.zero_le _
      have hclosed : ∀ z, ∑ a with G.src a = z, C.count a = ∑ a with G.tgt a = z, C.count a := by
        obtain ⟨e₁, Q, -, hCw⟩ := hC.walkFrom
        exact sum_count_closed hCw
      have hg : G.IsCirculation w fun a => f a - C.count a := by
        refine ⟨fun a ha => hf.1 a fun h0 => ha (by simp [h0]), fun z => ?_⟩
        rw [Finset.sum_tsub_distrib _ fun a _ => hle a, Finset.sum_tsub_distrib _ fun a _ => hle a,
          hf.2 z, hclosed z]
      have hlt : ∑ a, (f a - C.count a) < N := by
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C hC.1
        rw [← hN]
        refine Finset.sum_lt_sum (fun b _ => Nat.sub_le _ _) ⟨a, Finset.mem_univ a, ?_⟩
        have h1 : 0 < C.count a := List.count_pos_iff.2 ha
        have := hle a
        omega
      obtain ⟨Cs, hCs, hsum⟩ := ih _ hlt hg rfl
      refine ⟨C :: Cs, fun D hD => ?_, fun a => ?_⟩
      · rcases List.mem_cons.1 hD with rfl | hD
        · exact ⟨hC, fun a ha => hf.1 a (hCf a ha)⟩
        · exact hCs D hD
      · rw [List.flatten_cons, List.count_append, ← hsum a]
        have := hle a
        omega

/-- Regrouping a sum over a list of edges by edges. -/
theorem sum_map_eq_sum_count (L : List E) (g : E → ℤ) :
    (L.map g).sum = ∑ e, (L.count e : ℤ) * g e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, beq_iff_eq]
    rw [add_comm]
    congr 1
    simp

/-- Remark 1.6, second part: the component of `w` fails (I) if and only if it carries a nonzero
circulation `f` with values in `ℕ` and `∑_e f(e) v_p(1 / a_e) ≤ 0` for every `p ∈ P`. -/
theorem not_condIOn_iff_exists_circulation [Fintype V] (G : SlopeGraph.{u, v} V E) (w : V)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ¬ G.CondIOn w ↔ ∃ f : E → ℕ, G.IsCirculation w f ∧ (∃ e, f e ≠ 0) ∧
      ∀ p ∈ P, ∑ e, (f e : ℤ) * padicValRat p (G.slope e)⁻¹ ≤ 0 := by
  constructor
  · intro h
    obtain ⟨S, h0, hS, hz⟩ := not_not.1 h
    obtain ⟨Cs, rfl, hprod⟩ := G.exists_list_of_multiset S
    rw [hprod] at hz
    have hS' : ∀ C ∈ Cs, G.IsSimpleCycle C ∧ ∀ e ∈ C, G.InComp w e := fun C hC =>
      hS C (by simpa using hC)
    refine ⟨fun e => Cs.flatten.count e, ⟨fun e he => ?_, fun z => ?_⟩, ?_, fun p hp => ?_⟩
    · obtain ⟨C, hC, heC⟩ := List.mem_flatten.1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero he))
      exact (hS' C hC).2 e heC
    · clear h0 hS hprod hz
      induction Cs with
      | nil => simp
      | cons C Cs ih =>
        obtain ⟨e₁, Q, -, hCw⟩ := (hS' C (by simp)).1.walkFrom
        simp only [List.flatten_cons, List.count_append, Finset.sum_add_distrib]
        rw [sum_count_closed hCw z, ih fun D hD => hS' D (by simp [hD])]
    · obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil Cs (by simpa using h0)
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil C (hS' C hC).1.1
      exact ⟨e, (List.count_pos_iff.2 (List.mem_flatten.2 ⟨C, hC, he⟩)).ne'⟩
    · rw [← sum_map_eq_sum_count]
      exact (G.prod_int_iff hP hslope _).1 hz p hp
  · rintro ⟨f, hf, ⟨e₀, he₀⟩, hle⟩ hI
    obtain ⟨Cs, hCs, hsum⟩ := exists_cycles_of_circulation hf
    refine hI ⟨(Cs : Multiset (List E)), ?_, fun C hC => hCs C (by simpa using hC), ?_⟩
    · intro h0
      rw [Multiset.coe_eq_zero] at h0
      subst h0
      exact he₀ (by simpa using hsum e₀)
    · have h1 : (((Cs : Multiset (List E))).map fun C => (C.map G.slope).prod).prod =
          (Cs.flatten.map G.slope).prod := by
        rw [List.map_flatten, List.prod_flatten, List.map_map]
        simp [Function.comp_def]
      rw [h1]
      refine (G.prod_int_iff hP hslope _).2 fun p hp => ?_
      rw [sum_map_eq_sum_count]
      simpa only [hsum] using hle p hp

/-- The second linear program of Remark 1.6: a nonnegative rational circulation `f` on the component
of `w` with `∑_e f(e) = 1` and `∑_e f(e) v_p(1 / a_e) ≤ 0` for every `p ∈ P`. -/
def HasCirculation (G : SlopeGraph.{u, v} V E) (w : V) (P : Finset ℕ) : Prop :=
  ∃ f : E → ℚ, (∀ e, 0 ≤ f e) ∧ G.IsCirculation w f ∧ ∑ e, f e = 1 ∧
    ∀ p ∈ P, ∑ e, f e * ((padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ) ≤ 0

/-- Remark 1.6: normalizing an integer circulation, and clearing the denominators of a rational
one. -/
theorem not_condIOn_iff_hasCirculation [Fintype V] (G : SlopeGraph.{u, v} V E) (w : V)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    ¬ G.CondIOn w ↔ G.HasCirculation w P := by
  rw [G.not_condIOn_iff_exists_circulation w hP hslope]
  constructor
  · rintro ⟨f, ⟨hf1, hf2⟩, ⟨e₀, he₀⟩, hle⟩
    have hN : (0 : ℚ) < ∑ e, (f e : ℚ) := by
      refine Finset.sum_pos' (fun e _ => Nat.cast_nonneg _) ⟨e₀, Finset.mem_univ _, ?_⟩
      exact_mod_cast Nat.pos_of_ne_zero he₀
    set N : ℚ := ∑ e, (f e : ℚ) with hNdef
    refine ⟨fun e => f e / N, fun e => by positivity, ⟨fun e he => hf1 e fun h0 => he ?_,
      fun x => ?_⟩, ?_, fun p hp => ?_⟩
    · simp [h0]
    · rw [← Finset.sum_div, ← Finset.sum_div]
      congr 1
      exact_mod_cast hf2 x
    · rw [← Finset.sum_div]
      exact div_self hN.ne'
    · have h1 : ((∑ e, (f e : ℤ) * padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ) ≤ 0 := by
        exact_mod_cast hle p hp
      push_cast at h1
      have h2 : ∑ e, (f e : ℚ) / N * ((padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ) =
          (∑ e, (f e : ℚ) * ((padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ)) / N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun e _ => by ring
      rw [h2]
      exact div_nonpos_of_nonpos_of_nonneg h1 hN.le
  · rintro ⟨f, hf0, ⟨hf1, hf2⟩, hsum, hle⟩
    obtain ⟨D, hD, m, hm⟩ := wt_exists_nat_multiple Finset.univ f fun e _ => hf0 e
    have hm' : ∀ e, (m e : ℚ) = D * f e := fun e => hm e (Finset.mem_univ e)
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    refine ⟨m, ⟨fun e he => hf1 e fun h0 => he ?_, fun x => ?_⟩, ?_, fun p hp => ?_⟩
    · have := hm' e
      rw [h0, mul_zero] at this
      exact_mod_cast this
    · have h1 : ((∑ e with G.src e = x, m e : ℕ) : ℚ) = ((∑ e with G.tgt e = x, m e : ℕ) : ℚ) := by
        push_cast
        simp only [hm', ← Finset.mul_sum, hf2 x]
      exact_mod_cast h1
    · by_contra hne
      push Not at hne
      have h0 : ∀ e, f e = 0 := fun e => by
        have := hm' e
        rw [hne e, Nat.cast_zero] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hDq.ne'
      simp [h0] at hsum
    · have h1 : ((∑ e, (m e : ℤ) * padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ) =
          D * ∑ e, f e * ((padicValRat p (G.slope e)⁻¹ : ℤ) : ℚ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [hm' e]; ring
      have h2 := mul_nonpos_of_nonneg_of_nonpos hDq.le (hle p hp)
      rw [← h1] at h2
      exact_mod_cast h2

/-- Remark 1.6, last part: exactly one of the two rational linear programs is feasible, the weights
with a potential or the normalized circulation. -/
theorem potential_xor_circulation [Fintype V] (G : SlopeGraph.{u, v} V E) (w : V)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P) :
    (G.HasPotential w P ∨ G.HasCirculation w P) ∧
      ¬ (G.HasPotential w P ∧ G.HasCirculation w P) := by
  rw [← G.condIOn_iff_hasPotential w hP hslope, ← G.not_condIOn_iff_hasCirculation w hP hslope]
  exact ⟨em _, fun h => h.2 h.1⟩

end Circulation

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
