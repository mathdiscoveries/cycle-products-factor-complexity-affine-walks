/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Walks
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Lemmas

/-!
# Theorem A(b): few factors when (I) fails

Proposition 2.1 of the written proof. If (I) fails, some vertex `w` carries closed walks `Ω_n`
of length `nσ + π` and slope `q^n h`, with `σ ≥ 1` and `q ≥ 1` an integer (the block of
Section 2). For `1 ≤ K ≤ n` the walk `W` of length `Kn` is a prefix of the repetition of `Ω_n`; it
has at most `|Ω_n| ≤ (σ + π) n` distinct factors of length `n`. With zero translations the start
`x₀ = den(h)^K Δ^{|Ω_n|} 2^n` makes every state along `W` an integer at least `2^n`, and
`x₀ ≤ 2^{Bn}` with one `B` for all `1 ≤ K ≤ n`.

The block differs from the written one only in how the cycles are joined: each cycle `C` of
the multiset is entered by a walk from `w` and left by a walk back to `w`, and a cycle that
occurs several times in the multiset is listed several times. The bound `x_t ≥ 2^n` uses
`den(h)^K h^ϱ = num(h)^ϱ den(h)^{K-ϱ} ≥ 1` in place of the constant `h_*` of the written proof.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v} {G : SlopeGraph.{u, v} V E}

/-- The block of Section 2: when (I) fails, there are a vertex `w` and, for every `n`, a closed
walk at `w` of length `n σ + π` whose slope is `q ^ n * h`, with `σ ≥ 1`, `q ≥ 1` an integer and
`h > 0`. -/
theorem exists_block (hI : ¬ G.CondI) :
    ∃ (w : V) (σ π q : ℕ) (h : ℚ), 1 ≤ σ ∧ 1 ≤ q ∧ 0 < h ∧
      ∀ n : ℕ, ∃ Ω : List E, G.WalkFrom w w Ω ∧ Ω.length = n * σ + π ∧
        (Ω.map G.slope).prod = (q : ℚ) ^ n * h := by
  unfold CondI at hI
  push Not at hI
  obtain ⟨w, S, hS0, hS, z, hz⟩ := hI
  obtain ⟨L, rfl⟩ := Quot.exists_rep S
  change Multiset.ofList L ≠ 0 at hS0
  change ((Multiset.ofList L).map fun C => (C.map G.slope).prod).prod = (z : ℚ) at hz
  rw [Multiset.map_coe, Multiset.prod_coe] at hz
  have hLne : L ≠ [] := by
    rintro rfl
    exact hS0 rfl
  -- every cycle is entered from `w` and left back to `w`
  have hcyc : ∀ C ∈ L, ∃ (y : V) (P P' : List E), C ≠ [] ∧ G.WalkFrom w y P ∧
      G.WalkFrom y y C ∧ G.WalkFrom y w P' := by
    intro C hC
    obtain ⟨hsc, hreach⟩ := hS C hC
    obtain ⟨e, Q, rfl, hcl⟩ := hsc.walkFrom
    obtain ⟨h1, h2⟩ := hreach e (by simp)
    obtain ⟨P, hP⟩ := h1.exists_walkFrom
    obtain ⟨P', hP'⟩ := h2.exists_walkFrom
    exact ⟨G.src e, P, P', List.cons_ne_nil e Q, hP, hcl, hP'⟩
  have : Nonempty V := ⟨w⟩
  choose! y P P' hne hP hC hP' using hcyc
  -- the slopes of the cycles multiply to the positive integer `z`
  have hpos : ∀ D : List E, 0 < (D.map G.slope).prod := fun D =>
    List.prod_pos fun a ha => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
      exact G.slope_pos e
  have hz0 : 0 < z := by
    have : (0 : ℚ) < z := hz ▸ List.prod_pos fun a ha => by
      obtain ⟨D, -, rfl⟩ := List.mem_map.1 ha
      exact hpos D
    exact_mod_cast this
  refine ⟨w, (L.map List.length).sum,
    (L.map fun C => (P C).length + (P' C).length).sum, z.toNat,
    (L.map fun C => ((P C).map G.slope).prod * ((P' C).map G.slope).prod).prod,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil L hLne
    have h1 : (C.length : ℕ) ≤ (L.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hC)
    have h2 : 0 < C.length := List.length_pos_of_ne_nil (hne C hC)
    omega
  · omega
  · exact List.prod_pos fun a ha => by
      obtain ⟨D, -, rfl⟩ := List.mem_map.1 ha
      exact mul_pos (hpos _) (hpos _)
  · intro n
    refine ⟨(L.map fun C => P C ++ (List.replicate n C).flatten ++ P' C).flatten, ?_, ?_, ?_⟩
    · refine walkFrom_flatten fun D hD => ?_
      obtain ⟨C, hCL, rfl⟩ := List.mem_map.1 hD
      exact ((hP C hCL).append ((hC C hCL).flatten_replicate n)).append (hP' C hCL)
    · rw [List.length_flatten, List.map_map]
      have : ∀ C : List E, (List.length ∘ fun C => P C ++ (List.replicate n C).flatten ++ P' C) C
          = n * C.length + ((P C).length + (P' C).length) := by
        intro C
        simp only [Function.comp, List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul]
        ring
      rw [List.map_congr_left fun C _ => this C, List.sum_map_add, List.sum_map_mul_left]
    · have hzq : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by
        rw [show ((z.toNat : ℕ) : ℚ) = ((z.toNat : ℤ) : ℚ) by norm_cast, Int.toNat_of_nonneg hz0.le]
      rw [hzq, ← hz, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
      have : ∀ C : List E, ((List.prod ∘ List.map G.slope) ∘
          fun C => P C ++ (List.replicate n C).flatten ++ P' C) C =
          ((C.map G.slope).prod) ^ n *
            (((P C).map G.slope).prod * ((P' C).map G.slope).prod) := by
        intro C
        simp only [Function.comp, List.map_append, List.prod_append, List.map_flatten,
          List.prod_flatten, List.map_replicate, List.prod_replicate]
        ring
      have hpow : ∀ (l : List (List E)) (f : List E → ℚ),
          (l.map fun C => f C ^ n).prod = (l.map f).prod ^ n := by
        intro l f
        induction l with
        | nil => simp
        | cons C l ih => simp [ih, mul_pow]
      rw [List.map_congr_left fun C _ => this C, List.prod_map_mul, hpow]

/-- The periodic word of length `N` that repeats a nonempty word `Ω`: its `j`-th letter is
`Ω[j % |Ω|]`. -/
def periodicWord (Ω : List E) (hΩ : 0 < Ω.length) (N : ℕ) : List E :=
  List.ofFn fun j : Fin N => Ω[j.val % Ω.length]'(Nat.mod_lt _ hΩ)

/-- The periodic word of Section 2 has the prescribed length `N`; this gives the length `Kn` of
the walk in Theorem A(b). -/
@[simp] theorem length_periodicWord (Ω : List E) (hΩ : 0 < Ω.length) (N : ℕ) :
    (periodicWord Ω hΩ N).length = N := by
  unfold periodicWord
  exact List.length_ofFn

/-- Each letter of the periodic word is read off the block, used to check that the periodic
word is a walk and to count its factors. -/
theorem getElem_periodicWord (Ω : List E) (hΩ : 0 < Ω.length) (N j : ℕ)
    (hj : j < (periodicWord Ω hΩ N).length) :
    (periodicWord Ω hΩ N)[j] = Ω[j % Ω.length]'(Nat.mod_lt _ hΩ) := by
  simp only [periodicWord, List.getElem_ofFn]

/-- Repeating a closed walk gives a walk: the step across the end of `Ω` uses that `Ω` ends
where it starts. -/
theorem WalkFrom.isWalk_periodicWord {w : V} {Ω : List E} (hW : G.WalkFrom w w Ω)
    (hΩ : 0 < Ω.length) (N : ℕ) : G.IsWalk (periodicWord Ω hΩ N) := by
  refine List.isChain_iff_getElem.2 fun j hj => ?_
  rw [getElem_periodicWord, getElem_periodicWord]
  have hidx : ∀ (a b : ℕ) (ha : a < Ω.length) (hb : b < Ω.length), a = b → Ω[a] = Ω[b] := by
    rintro a b _ _ rfl
    rfl
  have hr := Nat.mod_lt j hΩ
  by_cases hlt : j % Ω.length + 1 < Ω.length
  · have hmod : (j + 1) % Ω.length = j % Ω.length + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hidx _ _ _ hlt hmod]
    exact hW.tgt_getElem _ hlt
  · have hlast : j % Ω.length = Ω.length - 1 := by omega
    have hmod : (j + 1) % Ω.length = 0 := by
      rw [← Nat.mod_add_mod, hlast, Nat.sub_add_cancel hΩ, Nat.mod_self]
    rw [hidx _ _ _ hΩ hmod, hidx _ _ hr (by omega) hlast]
    rw [hW.tgt_getElem_last hΩ, hW.src_getElem_zero hΩ]

/-- The factors of the periodic word repeat with period `|Ω|`, so there are at most `|Ω|` of
each length: the bound `p_W(n) ≤ ω_n` of Section 2. -/
theorem factorCount_periodicWord_le [DecidableEq E] (Ω : List E) (hΩ : 0 < Ω.length)
    (N n : ℕ) : factorCount (periodicWord Ω hΩ N) n ≤ Ω.length := by
  set W := periodicWord Ω hΩ N with hWdef
  set f : ℕ → List E := fun i => (W.drop i).take n with hf
  have key : ∀ i, i + n ≤ N → f i = f (i % Ω.length) := by
    intro i hi
    have hmi : i % Ω.length ≤ i := Nat.mod_le _ _
    apply List.ext_getElem
    · simp [hf, hWdef]; omega
    · intro j h1 h2
      simp only [hf, List.getElem_take, List.getElem_drop]
      rw [getElem_periodicWord, getElem_periodicWord]
      congr 1
      rw [Nat.mod_add_mod]
  unfold factorCount
  rw [← hf]
  calc ((range (W.length + 1 - n)).image f).card
      ≤ ((range Ω.length).image f).card := by
        apply card_le_card
        intro l hl
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        rw [mem_range, hWdef, length_periodicWord] at hi
        rw [key i (by omega)]
        exact mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ hΩ))
    _ ≤ (range Ω.length).card := card_image_le
    _ = Ω.length := card_range _

/-- Products along a periodic sequence: `∏_{j < ωϱ + t'} f (j % ω) = (∏_{j < ω} f j)^ϱ ·
∏_{j < t'} f j` for `t' ≤ ω`. This splits the slope of a prefix of the repeated block into
full blocks and one partial block. -/
theorem prod_range_mod {M : Type*} [CommMonoid M] (f : ℕ → M) {ω : ℕ} (ρ t' : ℕ)
    (ht' : t' ≤ ω) :
    ∏ j ∈ range (ω * ρ + t'), f (j % ω) = (∏ j ∈ range ω, f j) ^ ρ * ∏ j ∈ range t', f j := by
  have hblock : ∀ (a s : ℕ), s ≤ ω → ∏ j ∈ range s, f ((ω * a + j) % ω) = ∏ j ∈ range s, f j := by
    intro a s hs
    refine prod_congr rfl fun j hj => ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.1 hj) hs)]
  have hfull : ∀ a, ∏ j ∈ range (ω * a), f (j % ω) = (∏ j ∈ range ω, f j) ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show ω * (a + 1) = ω * a + ω by ring, prod_range_add, ih, hblock a ω le_rfl, pow_succ]
  rw [prod_range_add, hfull, hblock ρ t' ht']

/-- A positive integer, as a rational number: the states of Section 2 are such numbers. -/
def IsPosNat (x : ℚ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ (m : ℚ) = x

/-- Positive integers are closed under products; used to see that the states of Section 2 are
positive integers. -/
theorem IsPosNat.mul {x y : ℚ} (hx : IsPosNat x) (hy : IsPosNat y) : IsPosNat (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), by push_cast; rfl⟩

/-- Powers of a positive integer, for the powers that make up the states of Section 2. -/
theorem IsPosNat.pow {x : ℚ} (hx : IsPosNat x) (k : ℕ) : IsPosNat (x ^ k) := by
  induction k with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ k ih => rw [pow_succ]; exact ih.mul hx

/-- A natural number at least `1` is a positive integer; the base case for the states of
Section 2. -/
theorem isPosNat_natCast {m : ℕ} (hm : 1 ≤ m) : IsPosNat m := ⟨m, hm, rfl⟩

/-- Products of positive integers over a finite set, for the slope products along the walk of
Section 2. -/
theorem isPosNat_prod {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ j ∈ s, IsPosNat (f j)) :
    IsPosNat (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A common denominator `Δ ≥ 1` of all slopes: `Δ * a_e` is a positive integer for every
edge. -/
theorem exists_slope_denom [Fintype E] (G : SlopeGraph.{u, v} V E) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧ ∀ e, IsPosNat ((Δ : ℚ) * G.slope e) := by
  classical
  refine ⟨∏ e, (G.slope e).den, Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun e _ =>
    (G.slope e).den_nz), fun e => ?_⟩
  have hnum : 0 < (G.slope e).num := Rat.num_pos.2 (G.slope_pos e)
  refine ⟨(∏ e' ∈ univ.erase e, (G.slope e').den) * (G.slope e).num.toNat, ?_, ?_⟩
  · refine Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (prod_ne_zero_iff.2 fun e _ =>
      (G.slope e).den_nz) (by omega))
  · rw [← prod_erase_mul _ _ (mem_univ e)]
    push_cast
    rw [mul_assoc, Rat.den_mul_eq_num, show ((G.slope e).num.toNat : ℚ) = ((G.slope e).num : ℚ) by
      exact_mod_cast Int.toNat_of_nonneg hnum.le]

/-- Proposition 2.1 with natural-number constants: if (I) fails there are `A, B ≥ 1` such that
for `1 ≤ K ≤ n` the repeated block gives a walk of length `Kn` with natural states `x_t ≥ 2^n`
for zero translations, `x₀ ≤ 2^{Bn}`, and at most `An` factors of length `n`. -/
theorem few_factors_nat (hI : ¬ G.CondI) [Fintype E] [DecidableEq E] :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ K n : ℕ, 1 ≤ K → K ≤ n →
      ∃ (W : List E) (x : ℕ → ℕ), W.length = K * n ∧ G.IsWalk W ∧
        G.States (fun _ => 0) W (fun i => (x i : ℚ)) ∧ x 0 ≤ 2 ^ (B * n) ∧
        (∀ i, i ≤ K * n → 2 ^ n ≤ x i) ∧ factorCount W n ≤ A * n := by
  obtain ⟨w, σ, π, q, h, hσ, hq, hh, hblock⟩ := exists_block hI
  obtain ⟨Δ, hΔ, hΔe⟩ := exists_slope_denom G
  set c : ℕ := h.den * Δ with hc
  have hden : 1 ≤ h.den := Nat.one_le_iff_ne_zero.2 h.den_nz
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h.den_nz (by omega))
  refine ⟨σ + π, 1 + c * (1 + σ + π), by omega, by omega, fun K n hK hKn => ?_⟩
  have hn : 1 ≤ n := le_trans hK hKn
  obtain ⟨Ω, hΩw, hΩlen, hΩprod⟩ := hblock n
  set ω := Ω.length with hωdef
  have hnω : n ≤ ω := by rw [hΩlen]; nlinarith
  have hωle : ω ≤ (σ + π) * n := by rw [hΩlen]; nlinarith
  have hω : 0 < ω := by omega
  set W := periodicWord Ω hω (K * n) with hWdef
  set a : ℕ → ℚ := fun j => G.slope (Ω[j % ω]'(Nat.mod_lt _ hω)) with ha
  set x₀ : ℕ := h.den ^ K * Δ ^ ω * 2 ^ n with hx₀
  set X : ℕ → ℚ := fun t => (x₀ : ℚ) * ∏ j ∈ range t, a j with hX
  -- the full block has slope `q ^ n * h`
  have hfull : ∏ j ∈ range ω, a j = (q : ℚ) ^ n * h := by
    rw [← hΩprod, ← Fin.prod_univ_eq_prod_range]
    conv_rhs => rw [← List.ofFn_getElem (xs := Ω), List.map_ofFn, List.prod_ofFn]
    refine prod_congr rfl fun i _ => ?_
    simp only [ha, Function.comp, Nat.mod_eq_of_lt i.isLt]
  have hnum : IsPosNat (h * h.den) := by
    rw [Rat.mul_den_eq_num]
    have h0 : 0 < h.num := Rat.num_pos.2 hh
    exact ⟨h.num.toNat, by omega, by exact_mod_cast Int.toNat_of_nonneg h0.le⟩
  -- every state up to time `Kn` is `2^n` times a positive integer
  have key : ∀ t, t ≤ K * n → ∃ m : ℕ, 1 ≤ m ∧ (m : ℚ) * 2 ^ n = X t := by
    intro t ht
    set ρ := t / ω with hρ
    set t' := t % ω with ht'
    have hρK : ρ ≤ K := by
      calc ρ ≤ t / n := Nat.div_le_div_left hnω (by omega)
        _ ≤ K * n / n := Nat.div_le_div_right ht
        _ = K := Nat.mul_div_cancel K (by omega)
    have ht'ω : t' < ω := Nat.mod_lt _ hω
    have hsplit : X t = 2 ^ n * ((q : ℚ) ^ (n * ρ) * ((h * h.den) ^ ρ * (h.den : ℚ) ^ (K - ρ)) *
        ((Δ : ℚ) ^ (ω - t') * ∏ j ∈ range t', ((Δ : ℚ) * a j))) := by
      have ht : t = ω * ρ + t' := (Nat.div_add_mod t ω).symm
      have hamod : ∏ j ∈ range t, a j = ∏ j ∈ range t, a (j % ω) := by
        refine prod_congr rfl fun j _ => ?_
        simp only [ha, Nat.mod_mod]
      simp only [hX]
      rw [hamod, ht, prod_range_mod a ρ t' ht'ω.le, hfull, prod_mul_distrib, prod_const,
        card_range]
      · have e1 : (h.den : ℚ) ^ K = (h.den : ℚ) ^ ρ * (h.den : ℚ) ^ (K - ρ) := by
          rw [← pow_add, Nat.add_sub_cancel' hρK]
        have e2 : (Δ : ℚ) ^ ω = (Δ : ℚ) ^ (ω - t') * (Δ : ℚ) ^ t' := by
          rw [← pow_add, Nat.sub_add_cancel ht'ω.le]
        simp only [hx₀]
        push_cast
        rw [e1, e2]
        ring
    have hY : IsPosNat ((q : ℚ) ^ (n * ρ) * ((h * h.den) ^ ρ * (h.den : ℚ) ^ (K - ρ)) *
        ((Δ : ℚ) ^ (ω - t') * ∏ j ∈ range t', ((Δ : ℚ) * a j))) :=
      (((isPosNat_natCast hq).pow _).mul ((hnum.pow _).mul ((isPosNat_natCast hden).pow _))).mul
        (((isPosNat_natCast hΔ).pow _).mul (isPosNat_prod fun j _ => hΔe _))
    obtain ⟨m, hm, hmY⟩ := hY
    exact ⟨m, hm, by rw [hsplit, hmY, mul_comm]⟩
  -- the natural states
  have hx : ∀ t, ∃ m : ℕ, t ≤ K * n → (m : ℚ) = X t ∧ 2 ^ n ≤ m := by
    intro t
    by_cases ht : t ≤ K * n
    · obtain ⟨m, hm, hmX⟩ := key t ht
      exact ⟨m * 2 ^ n, fun _ => ⟨by push_cast; exact hmX, Nat.le_mul_of_pos_left _ hm⟩⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  choose x hxX using hx
  have hx0 : x 0 = x₀ := by
    have := (hxX 0 (Nat.zero_le _)).1
    simp only [hX, range_zero, prod_empty, mul_one] at this
    exact_mod_cast this
  refine ⟨W, x, length_periodicWord _ _ _, hΩw.isWalk_periodicWord hω _, ?_, ?_,
    fun i hi => (hxX i hi).2, ?_⟩
  · intro i hi
    have hi' : i < K * n := by rwa [length_periodicWord] at hi
    show (x (i + 1) : ℚ) = G.slope W[i] * (x i : ℚ) + 0
    rw [(hxX (i + 1) hi').1, (hxX i hi'.le).1, add_zero]
    simp only [hWdef]
    rw [getElem_periodicWord]
    simp only [hX, prod_range_succ, ha]
    ring
  · rw [hx0, hx₀]
    have h1 : h.den ^ K * Δ ^ ω ≤ c ^ ((1 + σ + π) * n) := by
      calc h.den ^ K * Δ ^ ω ≤ c ^ n * c ^ ((σ + π) * n) := by
            apply Nat.mul_le_mul
            · calc h.den ^ K ≤ c ^ K := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hΔ) _
                _ ≤ c ^ n := Nat.pow_le_pow_right hc1 hKn
            · calc Δ ^ ω ≤ c ^ ω := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hden) _
                _ ≤ c ^ ((σ + π) * n) := Nat.pow_le_pow_right hc1 hωle
        _ = c ^ ((1 + σ + π) * n) := by rw [← pow_add]; ring_nf
    have h2 : c ^ ((1 + σ + π) * n) ≤ 2 ^ (c * ((1 + σ + π) * n)) := by
      rw [pow_mul 2 c]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    calc h.den ^ K * Δ ^ ω * 2 ^ n ≤ 2 ^ (c * ((1 + σ + π) * n)) * 2 ^ n :=
          Nat.mul_le_mul_right _ (h1.trans h2)
      _ = 2 ^ ((1 + c * (1 + σ + π)) * n) := by rw [← pow_add]; ring_nf
  · calc factorCount W n ≤ ω := factorCount_periodicWord_le _ _ _ _
      _ ≤ (σ + π) * n := hωle

/-- Theorem A(b) in the form of `theoremA_b`: Proposition 2.1 with real constants, and the
failure of (II) for zero translations, these `A, B` and `η = 1` (the proof of Theorem A(b) in
Section 2, using `n = max n₀ K`). -/
theorem few_factors_of_not_condI [DecidableEq E] [Fintype E] (hI : ¬ G.CondI) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      (∀ K n : ℕ, 2 ≤ K → K ≤ n →
        ∃ (W : List E) (x : ℕ → ℕ), W.length = K * n ∧ G.IsWalk W ∧
          G.States (fun _ => 0) W (fun i => (x i : ℚ)) ∧
          ((x 0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n : ℝ)) ∧
          (∀ i, i ≤ K * n → 2 ^ n ≤ x i) ∧
          (factorCount W n : ℝ) ≤ A * (n : ℝ)) ∧
      ¬ G.CondIIAt (fun _ => 0) A B 1 := by
  obtain ⟨A, B, hA, hB, hall⟩ := few_factors_nat hI
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ ((B : ℝ) * (n : ℝ)) = ((2 ^ (B * n) : ℕ) : ℝ) := by
    intro n
    rw [← Nat.cast_mul, Real.rpow_natCast]
    push_cast
    rfl
  have hreal : ∀ K n : ℕ, 2 ≤ K → K ≤ n →
      ∃ (W : List E) (x : ℕ → ℕ), W.length = K * n ∧ G.IsWalk W ∧
        G.States (fun _ => 0) W (fun i => (x i : ℚ)) ∧
        ((x 0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((B : ℝ) * (n : ℝ)) ∧
        (∀ i, i ≤ K * n → 2 ^ n ≤ x i) ∧
        (factorCount W n : ℝ) ≤ (A : ℝ) * (n : ℝ) := by
    intro K n hK hKn
    obtain ⟨W, x, hlen, hW, hst, hx0, hxi, hfc⟩ := hall K n (by omega) hKn
    refine ⟨W, x, hlen, hW, hst, ?_, hxi, by exact_mod_cast hfc⟩
    rw [hpow]
    exact_mod_cast hx0
  refine ⟨A, B, by exact_mod_cast hA, by exact_mod_cast hB, hreal, ?_⟩
  rintro ⟨K, n₀, hK, hn₀, hII⟩
  obtain ⟨W, x, hlen, hW, hst, hx0, hxi, hfc⟩ := hreal K (max n₀ K) hK (le_max_right _ _)
  have hlt := hII (max n₀ K) (le_max_left _ _) W (fun i => (x i : ℚ)) hlen hW hst
    (by simpa using hx0) (fun i hi => ⟨?_, ?_⟩)
  · exact absurd hfc (not_le.2 hlt)
  · rw [one_mul, Real.rpow_natCast]
    simp only [Rat.cast_natCast, Nat.abs_cast]
    exact_mod_cast hxi i hi
  · simp only [Rat.den_natCast, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
