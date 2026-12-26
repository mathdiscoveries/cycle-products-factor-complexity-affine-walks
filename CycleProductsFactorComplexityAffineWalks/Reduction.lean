/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Component
public import CycleProductsFactorComplexityAffineWalks.RdRuns

/-!
# Reduction to one component (Section 4)

Lemma 4.2 of the written proof: a failure of (II) gives a counterexample sequence inside one
strongly connected component.

The proof follows the text. For each `i`, failure of (II) with `K = n₀ = i + 2` gives a long
walk with few factors; it is cut (`exists_runs` in `RdRuns`) at the edges whose source is not
reachable from their target, into at most `|V| + 1` runs each inside one component. Instead of
passing to infinite sets with limits in `[0, ∞]`, `exists_subseq_run` gives a subsequence along
which the runs before a run `j₀` have length `≤ C n` and the length of run `j₀` divided by `n`
tends to infinity; a second subsequence fixes the vertex at which run `j₀` starts (this fixes
the component). Lemma 4.1 is used with the constant `rdGrowth` in place of `a⁺` and `b⁺`, which
gives `B₁ = B + (m + 1) |V| (C + 1)` with `rdGrowth < 2^m`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Lemma 4.2. -/
theorem exists_compSeq [Fintype V] [Fintype E] [DecidableEq E] (G : SlopeGraph.{u, v} V E)
    (b : E → ℚ) {A B η : ℝ} (hB : 1 ≤ B) (h : ¬ G.CondIIAt b A B η) :
    ∃ (w : V) (B₁ : ℝ), B ≤ B₁ ∧ Nonempty (G.CompSeq w b A B B₁ η) := by
  classical
  unfold CondIIAt at h
  push Not at h
  have h' := fun i : ℕ => h (i + 2) (i + 2) (by omega) (by omega)
  choose n hn W X hlen hwalk hst hR1 hR2 hfc using h'
  -- the cut positions of the walk `W i`, and the bound on their number
  let P : ℕ → ℕ → Prop := fun i t => (W i).length ≤ t ∨
    ∃ ht : t < (W i).length, ¬ G.Reach (G.tgt (W i)[t]) (G.src (W i)[t])
  have hN : ∀ i, ∀ c : ℕ → ℕ, StrictMono c →
      (∀ j ≤ Fintype.card V, c j < (W i).length ∧ P i (c j)) → False := by
    intro i c hc hcP
    have hj : ∀ j : Fin (Fintype.card V + 1), (j : ℕ) ≤ Fintype.card V :=
      fun j => Nat.lt_succ_iff.1 j.isLt
    have hcut : ∀ j : Fin (Fintype.card V + 1), ∃ ht : c j < (W i).length,
        ¬ G.Reach (G.tgt (W i)[c j]) (G.src (W i)[c j]) := by
      intro j
      rcases (hcP j (hj j)).2 with h1 | h1
      · exact absurd (hcP j (hj j)).1 (not_lt.2 h1)
      · exact h1
    let f : Fin (Fintype.card V + 1) → V := fun j => G.src ((W i)[c j]'(hcP j (hj j)).1)
    have hf : Function.Injective f := by
      intro j j' hjj'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · obtain ⟨ht, hc'⟩ := hcut j
        exact G.src_ne_of_cut (hwalk i) (hc hlt) (hcP j' (hj j')).1 hc' hjj'
      · obtain ⟨ht, hc'⟩ := hcut j'
        exact G.src_ne_of_cut (hwalk i) (hc hlt) (hcP j (hj j)).1 hc' hjj'.symm
    have := Fintype.card_le_of_injective f hf
    simp at this
  have hruns := fun i => exists_runs (P i) (W i).length (Fintype.card V) (fun t ht => Or.inl ht)
    (hN i)
  choose len hcov hblock using hruns
  -- some run is longer than `C * n`, for every `C`, eventually
  have H : ∀ C : ℕ, ∀ᶠ i in Filter.atTop, ∃ j ≤ Fintype.card V, C * n i < len i j := by
    intro C
    rw [Filter.eventually_atTop]
    refine ⟨(Fintype.card V + 1) * (C + 1), fun i hi => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := hcov i
    rw [hlen i] at h1
    have h2 : ∑ j ∈ Finset.range (Fintype.card V + 1), (len i j + 1) ≤
        ∑ j ∈ Finset.range (Fintype.card V + 1), (C * n i + 1) :=
      Finset.sum_le_sum fun j hj => by
        have := hcon j (by simp only [Finset.mem_range] at hj; omega)
        omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    have hn1 : 2 ≤ n i := by have := hn i; omega
    nlinarith
  obtain ⟨σ, hσ, j₀, hj₀, C, hCb, hD⟩ := exists_subseq_run (Fintype.card V) len n H
  -- the start of the selected run
  let τ : ℕ → ℕ := fun i => ∑ μ ∈ Finset.range j₀, (len i μ + 1)
  have hτb : ∀ k, τ (σ k) ≤ Fintype.card V * (C + 1) * n (σ k) := by
    intro k
    have h1 : τ (σ k) ≤ ∑ μ ∈ Finset.range j₀, (C * n (σ k) + 1) :=
      Finset.sum_le_sum fun μ hμ => by
        have := hCb k μ (by simpa using hμ)
        omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have hn1 : 1 ≤ n (σ k) := by have := hn (σ k); omega
    calc τ (σ k) ≤ j₀ * (C * n (σ k) + 1) := h1
      _ ≤ Fintype.card V * ((C + 1) * n (σ k)) := Nat.mul_le_mul hj₀ (by nlinarith)
      _ = Fintype.card V * (C + 1) * n (σ k) := by ring
  -- fix the vertex at which the selected run starts
  let f : ℕ → Option V := fun k => ((W (σ k)).map G.src)[τ (σ k)]?
  obtain ⟨v', hv'⟩ := exists_frequently_eq f
  have hev : ∀ᶠ k in Filter.atTop, 1 ≤ len (σ k) j₀ := (hD 1).mono fun k hk => by omega
  obtain ⟨ψ, hψ, hψ'⟩ := Filter.extraction_of_frequently_atTop (hv'.and_eventually hev)
  let ρ : ℕ → ℕ := σ ∘ ψ
  have hρ : StrictMono ρ := hσ.comp hψ
  have hT1 : ∀ k, 1 ≤ len (ρ k) j₀ := fun k => (hψ' k).2
  have hblk : ∀ k t, τ (ρ k) ≤ t → t < τ (ρ k) + len (ρ k) j₀ →
      t < (W (ρ k)).length ∧
        ∀ ht : t < (W (ρ k)).length, G.Reach (G.tgt (W (ρ k))[t]) (G.src (W (ρ k))[t]) := by
    intro k t h1 h2
    have := hblock (ρ k) j₀ t h1 h2
    simp only [P, not_or, not_le, not_exists, not_not] at this
    exact this
  have hτT : ∀ k, τ (ρ k) + len (ρ k) j₀ ≤ (W (ρ k)).length := by
    intro k
    have := (hblk k (τ (ρ k) + len (ρ k) j₀ - 1) (by have := hT1 k; omega)
      (by have := hT1 k; omega)).1
    omega
  have hτL : ∀ k, τ (ρ k) < (W (ρ k)).length := fun k => by have := hτT k; have := hT1 k; omega
  have hfk : ∀ k, f (ψ k) = some (G.src ((W (ρ k))[τ (ρ k)]'(hτL k))) := by
    intro k
    show ((W (ρ k)).map G.src)[τ (ρ k)]? = _
    rw [List.getElem?_map, List.getElem?_eq_getElem (hτL k), Option.map_some]
  obtain ⟨v, rfl⟩ : ∃ v, v' = some v := ⟨_, (hψ' 0).1.symm.trans (hfk 0)⟩
  have hw : ∀ k, G.src ((W (ρ k))[τ (ρ k)]'(hτL k)) = v := fun k =>
    Option.some_injective _ ((hfk k).symm.trans (hψ' k).1)
  -- Lemma 4.1 and the constant `B₁`
  have hM := G.one_le_rdGrowth b
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (G.rdGrowth b) (one_lt_two : (1 : ℝ) < 2)
  have hR1' : ∀ k, |((X (ρ k) (τ (ρ k)) : ℚ) : ℝ)| ≤ (2 : ℝ) ^ ((B +
      (((m + 1) * (Fintype.card V * (C + 1)) : ℕ) : ℝ)) * (n (ρ k) : ℝ)) := by
    intro k
    set M := G.rdGrowth b
    set k₁ := Fintype.card V * (C + 1) * n (ρ k) with hk₁
    have hgrow := G.abs_states_le b (hst (ρ k)) (τ (ρ k)) (hτL k).le
    have h0 := hR1 (ρ k)
    have hk : τ (ρ k) ≤ k₁ := hτb (ψ k)
    have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ (B * (n (ρ k) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hQ : (k₁ : ℝ) + 1 ≤ (2 : ℝ) ^ k₁ := by
      have := (Nat.lt_two_pow_self (n := k₁))
      exact_mod_cast this
    have h3 : (2 : ℝ) ^ (B * (n (ρ k) : ℝ)) + k₁ ≤ (2 : ℝ) ^ (B * (n (ρ k) : ℝ)) * 2 ^ k₁ := by
      nlinarith
    calc |((X (ρ k) (τ (ρ k)) : ℚ) : ℝ)|
        ≤ M ^ τ (ρ k) * (|((X (ρ k) 0 : ℚ) : ℝ)| + τ (ρ k)) := hgrow
      _ ≤ M ^ k₁ * ((2 : ℝ) ^ (B * (n (ρ k) : ℝ)) + k₁) :=
          mul_le_mul (pow_le_pow_right₀ hM hk) (add_le_add h0 (by exact_mod_cast hk))
            (by positivity) (by positivity)
      _ ≤ ((2 : ℝ) ^ m) ^ k₁ * ((2 : ℝ) ^ (B * (n (ρ k) : ℝ)) * 2 ^ k₁) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hm.le k₁) h3 (by positivity)
            (by positivity)
      _ = _ := by
          rw [show (B + (((m + 1) * (Fintype.card V * (C + 1)) : ℕ) : ℝ)) * (n (ρ k) : ℝ) =
              B * (n (ρ k) : ℝ) + (((m + 1) * k₁ : ℕ) : ℝ) by rw [hk₁]; push_cast; ring,
            Real.rpow_add two_pos, Real.rpow_natCast]
          ring
  refine ⟨v, B + (((m + 1) * (Fintype.card V * (C + 1)) : ℕ) : ℝ), le_add_of_nonneg_right
    (Nat.cast_nonneg _), ⟨?_⟩⟩
  exact
    { n := fun k => n (ρ k)
      T := fun k => len (ρ k) j₀
      W := fun k => ((W (ρ k)).drop (τ (ρ k))).take (len (ρ k) j₀)
      x := fun k s => X (ρ k) (τ (ρ k) + s)
      two_le_n := fun k => by have := hn (ρ k); omega
      tendsto_n := Filter.tendsto_atTop_mono (fun k => by have := hn (ρ k); omega)
        hρ.tendsto_atTop
      one_le_T := hT1
      tendsto_T_div := by
        rw [Filter.tendsto_atTop]
        intro r
        filter_upwards [hψ.tendsto_atTop.eventually (hD ⌈r⌉₊)] with k hk
        have hnpos : (0 : ℝ) < n (ρ k) := by
          have := hn (ρ k)
          exact_mod_cast (by omega : 0 < n (ρ k))
        rw [le_div_iff₀ hnpos]
        have : ((⌈r⌉₊ * n (ρ k) : ℕ) : ℝ) < len (ρ k) j₀ := by exact_mod_cast hk
        push_cast at this
        nlinarith [Nat.le_ceil r]
      length_W := fun k => by
        simp only [List.length_take, List.length_drop]
        have := hτT k
        omega
      isWalk := fun k => ((hwalk _).drop _).take _
      inComp := fun k e he => by
        obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.1 he
        have hlt : m' < len (ρ k) j₀ := by simp at hm'; omega
        rw [List.getElem_take, List.getElem_drop, ← hw k]
        exact G.inComp_of_run (hwalk _) (a := τ (ρ k)) (c := τ (ρ k) + len (ρ k) j₀)
          (fun t h1 h2 ht => (hblk k t h1 h2).2 ht) (by omega) (by omega) _
      states := fun k m' hm' => by
        simp only [List.getElem_take, List.getElem_drop]
        exact hst (ρ k) (τ (ρ k) + m') (by have := hτT k; simp at hm'; omega)
      R1 := fun k => by simpa using hR1' k
      R2 := fun k s hs => hR2 (ρ k) (τ (ρ k) + s) (by have := hτT k; rw [hlen] at this; omega)
      R3 := fun k => (Nat.cast_le.2 (factorCount_drop_take_le _ _ _ _ (hτT k))).trans
        (hfc (ρ k)) }

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
