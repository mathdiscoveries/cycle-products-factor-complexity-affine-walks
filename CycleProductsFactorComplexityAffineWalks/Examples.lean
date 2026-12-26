/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Sanity
public import CycleProductsFactorComplexityAffineWalks.WtCertificates
public import Mathlib.Tactic.NormNum.Prime

/-!
# Examples for condition (I) (Examples 1.7–1.10)

* Example 1.7, for the graph `Sanity.loopsExample` with the loops `3/2` and `2/3`: the valuation
  vectors, the alternating walk of length `L`, its states, and its two factors of each length `n`
  with `1 ≤ n < L`. That this graph fails (I) is `Sanity.not_condI_loopsExample`.
* Example 1.8, `twoLoops`: one vertex with loops `15/4` and `10/3`. It satisfies (I), no single
  prime has positive valuation on both loops, and `2 v₂(M(W)) + 3 v₃(M(W)) = |W|`.
* Example 1.9, `twoWay`: two vertices with loops `3/2` and `2/3`, joined in both directions. It
  fails (I), and every closed walk that uses both loops uses both joining edges.
* Example 1.10, `oneWay`: the same loops joined in one direction only. It satisfies (I), although it
  has walks through both loops with slope `1`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Examples

open SlopeGraph

/-- The valuation of `p ^ k * (a / c)` with `a` and `c` prime to `p`; it evaluates the vectors
`d(e)` of the examples. -/
theorem padicValRat_eq {p : ℕ} (hp : p.Prime) {q : ℚ} (a c : ℕ) (k : ℤ) (ha : ¬ p ∣ a)
    (hc : ¬ p ∣ c) (hq : q = (p : ℚ) ^ k * ((a : ℚ) / c)) : padicValRat p q = k := by
  have := Fact.mk hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha0 : (a : ℚ) ≠ 0 := by
    have : a ≠ 0 := by rintro rfl; exact ha (dvd_zero p)
    exact_mod_cast this
  have hc0 : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; exact hc (dvd_zero p)
    exact_mod_cast this
  rw [hq, padicValRat.mul (zpow_ne_zero _ hp0) (div_ne_zero ha0 hc0), padicValRat.zpow,
    padicValRat.self hp.one_lt, padicValRat.div ha0 hc0, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd ha, padicValNat.eq_zero_of_not_dvd hc]
  simp

/-- Weights that are positive on every edge of a component are positive on its simple cycles; this
is how the weights of Examples 1.8 and 1.10 are used. -/
theorem condIOn_of_edgeVal_pos {V E : Type*} (G : SlopeGraph V E) {w : V} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hslope : ∀ e p, p.Prime → (p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) → p ∈ P)
    {lam : ℕ → ℝ} (hlam : ∀ p ∈ P, 0 ≤ lam p) (h : ∀ e, G.InComp w e → 0 < G.edgeVal P lam e) :
    G.CondIOn w := by
  refine G.condIOn_of_weights hP hslope hlam fun C hC hCw => ?_
  rw [G.sum_edgeVal hP]
  refine List.sum_pos _ (fun a ha => ?_) (by simpa using hC.1)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact h e (hCw e he)

/-! ## Example 1.7 -/

/-- Example 1.7: the valuation vectors `d(e) = (1, -1)` and `d(f) = (-1, 1)`, in the coordinates
`(v₂, v₃)`. -/
theorem loops_val :
    (padicValRat 2 (Sanity.loopsExample.slope false)⁻¹ = 1 ∧
      padicValRat 3 (Sanity.loopsExample.slope false)⁻¹ = -1) ∧
    (padicValRat 2 (Sanity.loopsExample.slope true)⁻¹ = -1 ∧
      padicValRat 3 (Sanity.loopsExample.slope true)⁻¹ = 1) := by
  refine ⟨⟨padicValRat_eq (by norm_num) 1 3 _ ?_ ?_ ?_, padicValRat_eq (by norm_num) 2 1 _ ?_ ?_ ?_⟩,
    ⟨padicValRat_eq (by norm_num) 3 1 _ ?_ ?_ ?_, padicValRat_eq (by norm_num) 1 2 _ ?_ ?_ ?_⟩⟩ <;>
  norm_num [Sanity.loopsExample]

/-- The alternating walk `e f e f ⋯` of length `L` in Example 1.7. -/
def altWalk (L : ℕ) : List Bool := List.ofFn fun i : Fin L => decide (i.val % 2 = 1)

/-- Example 1.7: along the alternating walk the zero translations carry the states
`2c, 3c, 2c, …`. -/
theorem states_altWalk (L : ℕ) (c : ℚ) :
    IsWalk Sanity.loopsExample (altWalk L) ∧
      States Sanity.loopsExample (fun _ => 0) (altWalk L)
        (fun i => if i % 2 = 0 then 2 * c else 3 * c) := by
  refine ⟨List.isChain_iff_getElem.2 fun _ _ => rfl, fun i hi => ?_⟩
  simp only [altWalk, List.getElem_ofFn, Sanity.loopsExample, decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]; ring
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega)]; ring

/-- Example 1.7: the alternating walk of length `L` has exactly two factors of each length `n` with
`1 ≤ n < L`. -/
theorem factorCount_altWalk {n L : ℕ} (hn : 1 ≤ n) (hL : n + 1 ≤ L) :
    factorCount (altWalk L) n = 2 := by
  have hlen : (altWalk L).length = L := by simp [altWalk]
  set f : ℕ → List Bool := fun i => ((altWalk L).drop i).take n with hf
  have hmod : ∀ i, i + n ≤ L → f i = f (i % 2) := by
    intro i hi
    apply List.ext_getElem
    · simp [hf, hlen]; omega
    · intro j h1 h2
      simp only [hf, altWalk, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      simp only [eq_iff_iff]
      omega
  have hne : f 0 ≠ f 1 := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp [hf, altWalk, show 0 < n by omega, show 0 < L by omega, show 1 < L by omega] at h0
  have himg : (Finset.range ((altWalk L).length + 1 - n)).image f = {f 0, f 1} := by
    ext l
    simp only [Finset.mem_image, Finset.mem_range, hlen, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hmod i (by omega)]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  change ((Finset.range ((altWalk L).length + 1 - n)).image f).card = 2
  rw [himg, Finset.card_pair hne]

/-! ## Example 1.8 -/

/-- Example 1.8: one vertex, a loop `false` of slope `15/4` and a loop `true` of slope `10/3`. -/
def twoLoops : SlopeGraph Unit Bool where
  src _ := ()
  tgt _ := ()
  slope e := if e then 10 / 3 else 15 / 4
  slope_pos e := by cases e <;> norm_num

/-- The valuation vectors `d(e) = (2, -1, -1)` and `d(f) = (-1, 1, -1)` of Example 1.8, in the
coordinates `(v₂, v₃, v₅)`. -/
theorem twoLoops_val :
    (padicValRat 2 (twoLoops.slope false)⁻¹ = 2 ∧ padicValRat 3 (twoLoops.slope false)⁻¹ = -1 ∧
      padicValRat 5 (twoLoops.slope false)⁻¹ = -1) ∧
    (padicValRat 2 (twoLoops.slope true)⁻¹ = -1 ∧ padicValRat 3 (twoLoops.slope true)⁻¹ = 1 ∧
      padicValRat 5 (twoLoops.slope true)⁻¹ = -1) := by
  refine ⟨⟨padicValRat_eq (by norm_num) 1 15 _ ?_ ?_ ?_,
    padicValRat_eq (by norm_num) 4 5 _ ?_ ?_ ?_, padicValRat_eq (by norm_num) 4 3 _ ?_ ?_ ?_⟩, ⟨padicValRat_eq (by norm_num) 3 5 _ ?_ ?_ ?_,
    padicValRat_eq (by norm_num) 1 10 _ ?_ ?_ ?_, padicValRat_eq (by norm_num) 3 2 _ ?_ ?_ ?_⟩⟩ <;>
  first
    | (norm_num; done)
    | (simp only [twoLoops]; norm_num [zpow_neg])

/-- The primes of the slopes in Example 1.8 are `2`, `3` and `5`. -/
theorem twoLoops_primes (e : Bool) (p : ℕ) (hp : p.Prime)
    (h : p ∣ (twoLoops.slope e).num.natAbs ∨ p ∣ (twoLoops.slope e).den) :
    p ∈ ({2, 3, 5} : Finset ℕ) := by
  have h' : p ∣ 60 := by
    cases e
    · have h1 : (twoLoops.slope false).num.natAbs = 15 := by simp only [twoLoops]; norm_num
      have h2 : (twoLoops.slope false).den = 4 := by simp only [twoLoops]; norm_num
      rw [h1, h2] at h
      rcases h with h | h <;> exact h.trans (by norm_num)
    · have h1 : (twoLoops.slope true).num.natAbs = 10 := by simp only [twoLoops]; norm_num
      have h2 : (twoLoops.slope true).den = 3 := by simp only [twoLoops]; norm_num
      rw [h1, h2] at h
      rcases h with h | h <;> exact h.trans (by norm_num)
  have hle := Nat.le_of_dvd (by norm_num) h'
  rw [show 60 = 2 * 2 * 3 * 5 by norm_num, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp (by norm_num), Nat.prime_dvd_prime_iff_eq hp (by norm_num),
    Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at h'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Example 1.8: no single prime has positive valuation on both loops. -/
theorem twoLoops_no_single_prime (p : ℕ) (hp : p.Prime) :
    ¬ ∀ e, 0 < padicValRat p (twoLoops.slope e)⁻¹ := by
  intro h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := twoLoops_val
  by_cases hpP : p ∈ ({2, 3, 5} : Finset ℕ)
  · have hf := h false
    have ht := h true
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpP
    rcases hpP with rfl | rfl | rfl <;> omega
  · have ht := h true
    have := Fact.mk hp
    rw [padicValRat.inv, wt_padicValRat_slope_eq_zero twoLoops _ twoLoops_primes hp hpP] at ht
    omega

/-- Example 1.8: the weights `(2, 3, 0)` and `(4, 6, 1)` have value `1` on both loops. -/
theorem twoLoops_weights (e : Bool) :
    2 * padicValRat 2 (twoLoops.slope e)⁻¹ + 3 * padicValRat 3 (twoLoops.slope e)⁻¹ = 1 ∧
      4 * padicValRat 2 (twoLoops.slope e)⁻¹ + 6 * padicValRat 3 (twoLoops.slope e)⁻¹ +
        padicValRat 5 (twoLoops.slope e)⁻¹ = 1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := twoLoops_val
  cases e
  · rw [h1, h2, h3]; norm_num
  · rw [h4, h5, h6]; norm_num

/-- Example 1.8: `2 v₂(M(W)) + 3 v₃(M(W)) = |W|` for every walk `W`, so one of the two valuations
is at least `|W| / 5`. Every edge word is a walk here. -/
theorem twoLoops_growth (W : List Bool) :
    2 * padicValRat 2 ((W.map twoLoops.slope).prod)⁻¹ +
        3 * padicValRat 3 ((W.map twoLoops.slope).prod)⁻¹ = W.length ∧
      (W.length : ℤ) ≤ 5 * max (padicValRat 2 ((W.map twoLoops.slope).prod)⁻¹)
        (padicValRat 3 ((W.map twoLoops.slope).prod)⁻¹) := by
  have h := twoLoops.sum_edgeVal (K := ℤ) (P := {2, 3})
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num) (fun p => p) W
  have he : ∀ e, twoLoops.edgeVal ({2, 3} : Finset ℕ) (fun p => (p : ℤ)) e = 1 := by
    intro e
    have := (twoLoops_weights e).1
    simpa [edgeVal] using this
  have hs : (W.map (twoLoops.edgeVal ({2, 3} : Finset ℕ) fun p => (p : ℤ))).sum = W.length := by
    rw [List.map_congr_left fun e _ => he e]
    simp
  rw [hs] at h
  clear hs he
  have h1 : 2 * padicValRat 2 ((W.map twoLoops.slope).prod)⁻¹ +
      3 * padicValRat 3 ((W.map twoLoops.slope).prod)⁻¹ = W.length := by
    rw [← h, Finset.sum_pair (by norm_num)]
    simp
  refine ⟨h1, ?_⟩
  have h2 := le_max_left (padicValRat 2 ((W.map twoLoops.slope).prod)⁻¹)
    (padicValRat 3 ((W.map twoLoops.slope).prod)⁻¹)
  have h3 := le_max_right (padicValRat 2 ((W.map twoLoops.slope).prod)⁻¹)
    (padicValRat 3 ((W.map twoLoops.slope).prod)⁻¹)
  omega

/-- Example 1.8 satisfies (I). -/
theorem condI_twoLoops : twoLoops.CondI := by
  refine condI_iff_forall_condIOn.2 fun w => condIOn_of_edgeVal_pos twoLoops (P := {2, 3, 5})
    (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num) twoLoops_primes
    (lam := fun p => if p = 2 then 2 else if p = 3 then 3 else 0) (fun p _ => ?_) fun e _ => ?_
  · split_ifs <;> norm_num
  · have h : (((2 * padicValRat 2 (twoLoops.slope e)⁻¹ +
        3 * padicValRat 3 (twoLoops.slope e)⁻¹ : ℤ)) : ℝ) = 1 := by
      exact_mod_cast (twoLoops_weights e).1
    push_cast at h
    simp only [edgeVal]
    rw [Finset.sum_insert (by norm_num), Finset.sum_pair (by norm_num)]
    simp only [reduceIte, show (3 : ℕ) ≠ 2 by norm_num, show (5 : ℕ) ≠ 2 by norm_num,
      show (5 : ℕ) ≠ 3 by norm_num]
    linarith

/-- Example 1.8: `(15/4)^i (10/3)^j` is an integer only for `i = j = 0`. -/
theorem twoLoops_int {i j : ℕ} (h : ∃ z : ℤ, (15 / 4 : ℚ) ^ i * (10 / 3) ^ j = z) :
    i = 0 ∧ j = 0 := by
  by_contra hne
  refine not_int_of_closed condI_twoLoops (x := ())
    (W := List.replicate i false ++ List.replicate j true) ?_ ?_ ?_
  · have : ∀ W : List Bool, twoLoops.WalkFrom () () W := fun W => by
      induction W with
      | nil => rfl
      | cons e W ih => exact ⟨rfl, ih⟩
    exact this _
  · intro h0
    simp at h0
    exact hne h0
  · obtain ⟨z, hz⟩ := h
    refine ⟨z, ?_⟩
    rw [← hz]
    simp [twoLoops]

/-! ## Examples 1.9 and 1.10 -/

/-- Example 1.9: vertices `u = false` and `v = true`; edge `0` is a loop at `u` of slope `3/2`, edge
`1` a loop at `v` of slope `2/3`, edge `2` goes from `u` to `v` with slope `1/5`, and edge `3` from
`v` to `u` with slope `1/7`. -/
def twoWay : SlopeGraph Bool (Fin 4) where
  src := ![false, true, false, true]
  tgt := ![false, true, true, false]
  slope := ![3 / 2, 2 / 3, 1 / 5, 1 / 7]
  slope_pos e := by fin_cases e <;> norm_num

/-- Example 1.9 is one component. -/
theorem twoWay_reach (x y : Bool) : twoWay.Reach x y := by
  have h1 : twoWay.Reach false true := Relation.ReflTransGen.single ⟨2, rfl, rfl⟩
  have h2 : twoWay.Reach true false := Relation.ReflTransGen.single ⟨3, rfl, rfl⟩
  cases x <;> cases y
  · exact Relation.ReflTransGen.refl
  · exact h1
  · exact h2
  · exact Relation.ReflTransGen.refl

/-- Example 1.9 fails (I): the two loops have product `1`. -/
theorem not_condI_twoWay : ¬ twoWay.CondI := by
  intro h
  refine h ⟨false, {[0], [1]}, by simp, fun C hC => ⟨?_, fun e _ =>
    ⟨twoWay_reach _ _, twoWay_reach _ _⟩⟩, 1, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      exact ⟨by simp, List.isChain_singleton _, by simp, rfl⟩
  · simp [twoWay]

/-- Example 1.9: every closed walk that uses both loops also uses both joining edges. -/
theorem twoWay_closed {x : Bool} {W : List (Fin 4)} (hW : twoWay.WalkFrom x x W) (h0 : 0 ∈ W)
    (h1 : 1 ∈ W) : 2 ∈ W ∧ 3 ∈ W := by
  -- the joining edges occur equally often
  have hbal := sum_count_closed hW false
  have e1 : (Finset.univ.filter fun e => twoWay.src e = false) = {0, 2} := by decide
  have e2 : (Finset.univ.filter fun e => twoWay.tgt e = false) = {0, 3} := by decide
  rw [e1, e2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hbal
  -- without them a walk stays at one vertex
  have hstay : ∀ (L : List (Fin 4)) (y z : Bool), twoWay.WalkFrom y z L → 2 ∉ L → 3 ∉ L →
      ∀ e ∈ L, twoWay.src e = y := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro y z hL h2 h3 e he
      have hloop : twoWay.tgt a = twoWay.src a := by
        have h2' : a ≠ 2 := fun h => h2 (by simp [h])
        have h3' : a ≠ 3 := fun h => h3 (by simp [h])
        revert h2' h3'
        clear * -
        revert a
        decide
      rcases List.mem_cons.1 he with rfl | he
      · exact hL.1
      · rw [ih _ z hL.2 (fun h => h2 (by simp [h])) (fun h => h3 (by simp [h])) e he, hloop, hL.1]
  have hiff : 2 ∈ W ↔ 3 ∈ W := by
    rw [← List.count_pos_iff, ← List.count_pos_iff]
    omega
  by_cases h2 : 2 ∈ W
  · exact ⟨h2, hiff.1 h2⟩
  · exfalso
    have h3 : 3 ∉ W := fun h => h2 (hiff.2 h)
    have a0 := hstay W x x hW h2 h3 0 h0
    have a1 := hstay W x x hW h2 h3 1 h1
    rw [← a0] at a1
    exact absurd a1 (by decide)

/-- Example 1.10: vertices `u = false` and `v = true`; edge `0` is a loop at `u` of slope `3/2`,
edge `1` a loop at `v` of slope `2/3`, and edge `2` goes from `u` to `v` with slope `1`. -/
def oneWay : SlopeGraph Bool (Fin 3) where
  src := ![false, true, false]
  tgt := ![false, true, true]
  slope := ![3 / 2, 2 / 3, 1]
  slope_pos e := by fin_cases e <;> norm_num

/-- Example 1.10: `u` cannot be reached from `v`, so the components are `{u}` and `{v}`. -/
theorem oneWay_not_reach : ¬ oneWay.Reach true false := by
  have h : ∀ y, oneWay.Reach true y → y = true := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨e, h1, h2⟩ := hstep
      rw [ih] at h1
      rw [← h2]
      revert h1
      clear * -
      revert e
      decide
  intro h0
  exact absurd (h _ h0) (by decide)

/-- Example 1.10 satisfies (I), with the weights `(2, 1)` on `{u}` and `(1, 2)` on `{v}` in the
coordinates `(v₂, v₃)`. -/
theorem condI_oneWay : oneWay.CondI := by
  have hP : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  have hslope : ∀ e p, p.Prime →
      (p ∣ (oneWay.slope e).num.natAbs ∨ p ∣ (oneWay.slope e).den) → p ∈ ({2, 3} : Finset ℕ) := by
    intro e p hp h
    have h' : p ∣ 2 * 3 := by
      have h0 : (oneWay.slope e).num.natAbs ∣ 6 ∧ (oneWay.slope e).den ∣ 6 := by
        fin_cases e <;> simp only [oneWay] <;> norm_num
      rcases h with h | h
      · exact h.trans h0.1
      · exact h.trans h0.2
    rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at h'
    simpa using h'
  have hv : (padicValRat 2 (oneWay.slope 0)⁻¹ = 1 ∧ padicValRat 3 (oneWay.slope 0)⁻¹ = -1) ∧
      (padicValRat 2 (oneWay.slope 1)⁻¹ = -1 ∧ padicValRat 3 (oneWay.slope 1)⁻¹ = 1) := by
    refine ⟨⟨padicValRat_eq (by norm_num) 1 3 _ ?_ ?_ ?_,
      padicValRat_eq (by norm_num) 2 1 _ ?_ ?_ ?_⟩, ⟨padicValRat_eq (by norm_num) 3 1 _ ?_ ?_ ?_,
      padicValRat_eq (by norm_num) 1 2 _ ?_ ?_ ?_⟩⟩ <;>
    first
      | (norm_num; done)
      | (simp only [oneWay]; norm_num [zpow_neg])
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv
  refine condI_iff_forall_condIOn.2 fun w => ?_
  cases w with
  | false =>
    refine condIOn_of_edgeVal_pos oneWay hP hslope (lam := fun p => if p = 2 then 2 else 1)
      (fun p _ => by split_ifs <;> norm_num) fun e he => ?_
    have he0 : e = 0 := by
      have h5 : oneWay.tgt e ≠ true := fun h => oneWay_not_reach (h ▸ he.2.2.2)
      revert h5
      clear * -
      revert e
      decide
    subst he0
    rw [edgeVal, Finset.sum_pair (by norm_num), h1, h2]
    norm_num
  | true =>
    refine condIOn_of_edgeVal_pos oneWay hP hslope (lam := fun p => if p = 2 then 1 else 2)
      (fun p _ => by split_ifs <;> norm_num) fun e he => ?_
    have he1 : e = 1 := by
      have h5 : oneWay.src e ≠ false := fun h => oneWay_not_reach (h ▸ he.1)
      revert h5
      clear * -
      revert e
      decide
    subst he1
    rw [edgeVal, Finset.sum_pair (by norm_num), h3, h4]
    norm_num

/-- Example 1.10: around the first loop `n` times, across, and around the second loop `n` times is a
walk of slope `1`. -/
theorem oneWay_walk (n : ℕ) :
    oneWay.WalkFrom false true (List.replicate n 0 ++ [2] ++ List.replicate n 1) ∧
      ((List.replicate n 0 ++ [2] ++ List.replicate n 1 : List (Fin 3)).map
        oneWay.slope).prod = 1 := by
  have h0 : oneWay.WalkFrom false false (List.replicate n 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨rfl, ih⟩
  have h1 : oneWay.WalkFrom true true (List.replicate n 1) := by
    clear h0
    induction n with
    | zero => rfl
    | succ n ih => exact ⟨rfl, ih⟩
  have h2 : oneWay.WalkFrom false true [2] := ⟨rfl, rfl⟩
  refine ⟨(h0.append h2).append h1, ?_⟩
  have h3 : ∀ a c : ℚ, a * c = 1 → a ^ n * (1 * 1) * c ^ n = 1 := fun a c h => by
    rw [mul_one, mul_one, ← mul_pow, h, one_pow]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  exact h3 (3 / 2) (2 / 3) (by norm_num)

end Examples

end CycleProductsFactorComplexityAffineWalks
