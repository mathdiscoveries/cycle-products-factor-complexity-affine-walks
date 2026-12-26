/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyAssembly
public import CycleProductsFactorComplexityAffineWalks.Weights
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.PrimeFin

/-!
# Proposition 8.2, conclusion: a system from a counterexample sequence under (I)

The set `S` of Section 6.1 (`primeSet`: the primes dividing a numerator or denominator of a
slope, or a denominator of a translation), the global data (`exists_globalOK`, from linear
growth, Lemma 1.4), the choice of the order `k_i` (Lemma 5.2(b), `FG.exists_order`) and of the
threshold `ℓ_i` (`FG.exists_short_long`) at each scale, and the final assembly
`exists_system_of_compSeq`, for a finite graph satisfying (I), `A > 0`, `1 ≤ B ≤ B₁` and
`0 < η ≤ 1`.

Departures from the written text: the constants are `β = ⌊3A + 2⌋`, `β' = ⌊6A + 3⌋`,
`L = ⌈2(A + 1)⌉` and `D = ⌈8 β log₂ h / η⌉ + 2β + 2`; the threshold is chosen at every scale
separately (no subsequence is extracted), and the scales start at an index `i₀` from which
`n_i < T_i` and `η n_i ≥ 2`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset Filter

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- The set `S` of Section 6.1: the primes dividing the numerator or the denominator of a slope,
or the denominator of a translation. -/
def primeSet [Fintype E] (G : SlopeGraph.{u, v} V E) (b : E → ℚ) : Finset ℕ :=
  univ.biUnion fun e => (G.slope e).num.natAbs.primeFactors ∪ (G.slope e).den.primeFactors ∪
    (b e).den.primeFactors

variable [Fintype E] {G : SlopeGraph.{u, v} V E} {b : E → ℚ}

/-- Section 6.1: `S` consists of primes. -/
theorem primeSet_prime : ∀ p ∈ G.primeSet b, p.Prime := by
  intro p hp
  obtain ⟨e, -, he⟩ := mem_biUnion.1 hp
  rcases mem_union.1 he with he | he
  · rcases mem_union.1 he with he | he <;> exact Nat.prime_of_mem_primeFactors he
  · exact Nat.prime_of_mem_primeFactors he

/-- Section 6.1: primes dividing the numerator or the denominator of a slope lie in `S`. -/
theorem mem_primeSet_of_slope (e : E) {p : ℕ} (hp : p.Prime)
    (h : p ∣ (G.slope e).num.natAbs ∨ p ∣ (G.slope e).den) : p ∈ G.primeSet b := by
  refine mem_biUnion.2 ⟨e, mem_univ _, mem_union.2 (Or.inl (mem_union.2 ?_))⟩
  rcases h with h | h
  · exact Or.inl (Nat.mem_primeFactors.2 ⟨hp, h,
      Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (G.slope_pos e).ne')⟩)
  · exact Or.inr (Nat.mem_primeFactors.2 ⟨hp, h, (Rat.den_pos _).ne'⟩)

/-- Section 6.1: primes dividing the denominator of a translation lie in `S`. -/
theorem mem_primeSet_of_b (e : E) {p : ℕ} (hp : p.Prime) (h : p ∣ (b e).den) :
    p ∈ G.primeSet b :=
  mem_biUnion.2 ⟨e, mem_univ _, mem_union.2 (Or.inr (Nat.mem_primeFactors.2
    ⟨hp, h, (Rat.den_pos _).ne'⟩))⟩

/-- The global data of Section 6.1: weights and constants of linear growth (Lemma 1.4) over
`S`, and `h = ∑_e 2 H(a_e) H(b_e) + 1`. -/
theorem exists_globalOK [Fintype V] (G : SlopeGraph.{u, v} V E) (hI : G.CondI) (wv : V)
    (b : E → ℚ) :
    ∃ (lam : ℕ → ℝ) (cg Cg : ℝ) (h : ℕ), GlobalOK G wv b (G.primeSet b) lam cg Cg h := by
  obtain ⟨lam, cg, Cg, hcg, hlam, hlin⟩ := exists_linear_growth G hI wv (G.primeSet b)
    primeSet_prime fun e p hp h => mem_primeSet_of_slope e hp h
  refine ⟨lam, cg, Cg, ∑ e, 2 * height (G.slope e) * height (b e) + 1,
    { cg_pos := hcg
      lam_nonneg := hlam
      primes := primeSet_prime
      lin := hlin
      one_le_h := Nat.le_add_left _ _
      hh := fun e => le_trans (single_le_sum (f := fun e => 2 * height (G.slope e) * height (b e))
        (fun _ _ => Nat.zero_le _) (mem_univ e)) (Nat.le_succ _)
      slope_unit := fun e => ⟨G.slope_pos e, fun p hp h => mem_primeSet_of_slope e hp h⟩
      b_int := fun e p hp h => mem_primeSet_of_b e hp h }⟩

/-- Proposition 8.2: on a finite graph satisfying (I), with `A > 0`, `1 ≤ B ≤ B₁` and `0 < η ≤ 1`,
a counterexample sequence in a component gives a system over some finite set of primes. -/
theorem exists_system_of_compSeq [Fintype V] [DecidableEq E] (G : SlopeGraph.{u, v} V E)
    (hI : G.CondI) (w : V) (b : E → ℚ) {A B B₁ η : ℝ} (hA : 0 < A) (hB : 1 ≤ B)
    (hBB : B ≤ B₁) (hη : 0 < η) (hη1 : η ≤ 1) (D : G.CompSeq w b A B B₁ η) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ Nonempty (System S) := by
  obtain ⟨lam, cg, Cg, h, hg⟩ := exists_globalOK G hI w b
  refine ⟨G.primeSet b, primeSet_prime, ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, β = ⌊3 * A + 2⌋₊ := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : ℕ, β' = ⌊6 * A + 3⌋₊ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌈2 * (A + 1)⌉₊ := ⟨_, rfl⟩
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = ⌈8 * β * hlog h / η⌉₊ + 2 * β + 2 := ⟨_, rfl⟩
  have hD2 : 2 ≤ Dn := by omega
  have hDβ : 2 * β ≤ Dn := by omega
  have hDsep : 8 * β * hlog h ≤ Dn * η := by
    have h1 : (⌈8 * β * hlog h / η⌉₊ : ℝ) ≤ Dn := by
      rw [hDn]; push_cast
      have : (0 : ℝ) ≤ β := by positivity
      linarith
    exact (div_le_iff₀ hη).1 (le_trans (Nat.le_ceil _) h1)
  -- the order `k` and the threshold `ℓ` at each scale
  have hchoice : ∀ i, ∃ k ℓ : ℕ, D.n i < D.T i → 1 ≤ k ∧ k < D.n i ∧ D.n i ≤ 2 * k ∧
      (FG.marks (D.W i) k).card ≤ β ∧ (FG.trMarks (D.W i) k).card ≤ β' ∧
      (FG.facs (D.W i) k).card ≤ L * k ∧ Dn * ℓ ≤ k ∧
      ∀ r, FG.IsMarked (D.W i) k r → r < (D.W i).length - k →
        FG.nxt (D.W i) k r - r ≤ ℓ ∨ k < (FG.nxt (D.W i) k r - r) * Dn ^ β' := by
    intro i
    by_cases hnT : D.n i < D.T i
    · have hnT' : D.n i < (D.W i).length := by rw [D.length_W]; exact hnT
      obtain ⟨k, hk1, hkn, hnk, hm, htm, hf⟩ :=
        FG.exists_order (D.two_le_n i) hnT' hA.le (D.R3 i)
      have htm' : (FG.trMarks (D.W i) k).card ≤ β' := by rw [hβ']; exact Nat.le_floor htm
      obtain ⟨ℓ, hℓ, hgap⟩ := FG.exists_short_long (D := Dn) hk1 hD2 htm'
      refine ⟨k, ℓ, fun _ => ⟨hk1, hkn, hnk, by rw [hβ]; exact Nat.le_floor hm, htm', ?_, hℓ,
        hgap⟩⟩
      have : ((FG.facs (D.W i) k).card : ℝ) ≤ ((L * k : ℕ) : ℝ) := by
        push_cast
        refine le_trans hf (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [hL]; exact Nat.le_ceil _
      exact_mod_cast this
    · exact ⟨0, 0, fun h => absurd h hnT⟩
  choose kk ℓℓ hkl using hchoice
  -- the starting index `i₀`
  have hev : ∀ᶠ i in atTop, D.n i < D.T i ∧ 2 ≤ η * D.n i := by
    filter_upwards [D.tendsto_T_div.eventually_gt_atTop 1,
      (tendsto_natCast_atTop_atTop.comp D.tendsto_n).eventually_ge_atTop (2 / η)] with i h1 h2
    have hn0 : (0 : ℝ) < D.n i := by have := D.two_le_n i; positivity
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hn0, one_mul] at h1; exact_mod_cast h1
    · rw [Function.comp_apply, div_le_iff₀ hη] at h2; linarith
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  have hΛ : 0 < ∑ p ∈ G.primeSet b, lam p := by
    by_contra hcon; push Not at hcon
    have hz := (sum_eq_zero_iff_of_nonneg hg.lam_nonneg).1
      (le_antisymm hcon (sum_nonneg hg.lam_nonneg))
    obtain ⟨i, hi⟩ := (D.tendsto_T_div.eventually_gt_atTop (Cg / cg)).exists
    have hl := hg.lin (D.W i) (D.isWalk i) (D.inComp i)
    rw [sum_eq_zero fun p hp => by rw [hz p hp, zero_mul], D.length_W] at hl
    have hn1 : (1 : ℝ) ≤ D.n i := by have := D.two_le_n i; exact_mod_cast (by omega : 1 ≤ D.n i)
    have h1 : (D.T i : ℝ) / D.n i ≤ D.T i := div_le_self (by positivity) hn1
    have h2 : (D.T i : ℝ) ≤ Cg / cg := (le_div_iff₀ hg.cg_pos).2 (by linarith)
    linarith
  have hs : ∀ i, ScaleOK G w b B B₁ η h β β' L Dn (D.W (i + i₀)) (D.x (i + i₀)) (D.n (i + i₀))
      (kk (i + i₀)) (ℓℓ (i + i₀)) := by
    intro i
    obtain ⟨hn, hηn⟩ := hi₀ (i + i₀) (by omega)
    obtain ⟨hk1, hkn, hnk, hm, htm, hf, hℓ, hgap⟩ := hkl (i + i₀) hn
    refine
      { isWalk := D.isWalk _
        inComp := D.inComp _
        states := D.states _
        R1 := D.R1 _
        R2 := fun s hs => D.R2 _ s (by rw [← D.length_W]; exact hs)
        one_le_k := hk1
        k_le_n := hkn.le
        n_le := hnk
        k_lt := by rw [D.length_W]; omega
        marks_le := hm
        trMarks_le := htm
        facs_le := hf
        two_βℓ := le_trans (Nat.mul_le_mul_right _ hDβ) hℓ
        gap := hgap
        sep := ?_
        large := hηn }
    rw [pow_eq_two_rpow hg.one_le_h]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hℓn : ((Dn * ℓℓ (i + i₀) : ℕ) : ℝ) ≤ D.n (i + i₀) := by exact_mod_cast hℓ.trans hkn.le
    push_cast at hℓn ⊢
    have h1 : 8 * β * hlog h * ℓℓ (i + i₀) ≤ Dn * η * ℓℓ (i + i₀) :=
      mul_le_mul_of_nonneg_right hDsep (by positivity)
    have h2 : η * (Dn * ℓℓ (i + i₀)) ≤ η * D.n (i + i₀) := mul_le_mul_of_nonneg_left hℓn hη.le
    linarith
  have hk : Tendsto (fun i => kk (i + i₀)) atTop atTop := tendsto_atTop.2 fun M => by
    filter_upwards [(D.tendsto_n.comp (tendsto_add_atTop_nat i₀)).eventually_ge_atTop (2 * M)]
      with i hi
    rw [Function.comp_apply] at hi
    have := (hkl (i + i₀) (hi₀ (i + i₀) (by omega)).1).2.2.1
    omega
  have hT : ∀ C : ℝ, ∀ᶠ i in atTop, C * kk (i + i₀) + kk (i + i₀) < (D.W (i + i₀)).length := by
    intro C
    filter_upwards [(D.tendsto_T_div.comp (tendsto_add_atTop_nat i₀)).eventually_gt_atTop
      (|C| + 1)] with i hi
    rw [Function.comp_apply] at hi
    have hn0 : (0 : ℝ) < D.n (i + i₀) := by have := D.two_le_n (i + i₀); positivity
    rw [lt_div_iff₀ hn0] at hi
    have hkn : (kk (i + i₀) : ℝ) ≤ D.n (i + i₀) := by
      exact_mod_cast (hkl (i + i₀) (hi₀ (i + i₀) (by omega)).1).2.1.le
    have h1 : C * kk (i + i₀) ≤ |C| * kk (i + i₀) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : (|C| + 1) * kk (i + i₀) ≤ (|C| + 1) * D.n (i + i₀) :=
      mul_le_mul_of_nonneg_left hkn (by positivity)
    rw [D.length_W]
    linarith
  exact system_of_scales hg (by linarith) (by linarith) hη hη1 (by omega) hΛ
    (sum_nonneg fun e _ => abs_nonneg ((b e / G.slope e : ℚ) : ℝ))
    (fun e => single_le_sum (f := fun e => |((b e / G.slope e : ℚ) : ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ e))
    (fun i => D.W (i + i₀)) (fun i => D.x (i + i₀)) (fun i => D.n (i + i₀))
    (fun i => kk (i + i₀)) (fun i => ℓℓ (i + i₀)) hs hk hT

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
