/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Converse
public import CycleProductsFactorComplexityAffineWalks.Forward
public import CycleProductsFactorComplexityAffineWalks.LastDigit

/-!
# The compared theorems

The statements of `Challenge.lean`, proved: Theorem A(a) from `SlopeGraph.condII_of_condI`
(Sections 3–10 of the written proof), Theorem A(b) from `SlopeGraph.few_factors_of_not_condI`
(Section 2), Theorem A from the two parts, and Theorem B from `theoremB_of_condII` (Section 11)
with Theorem A(a) applied to the digit graph of `T_b`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

open Filter

/-- **Theorem A(a)**: for every finite directed multigraph `G` with positive rational slopes,
given the two published theorems `SUnitFiniteness` and `SchlickeweiSubspace`, condition (I)
implies condition (II). -/
theorem theoremA_a.{u, v} (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
    (G : SlopeGraph.{u, v} V E) :
    G.CondI → G.CondII := by
  exact G.condII_of_condI hSU hST

/-- **Theorem A(b)**, with no further hypothesis: for every finite directed multigraph `G` with
positive rational slopes, if condition (I) fails there are reals `A ≥ 1` and `B ≥ 1` such that,
for all integers `K ≥ 2` and `n ≥ K`, some walk `W` of length `K * n` carries states
`x 0, …, x (K * n)` for the zero translations that are natural numbers with
`x 0 ≤ 2 ^ (B * n)` and `x i ≥ 2 ^ n` for every `0 ≤ i ≤ K * n`, and `W` has at most `A * n`
distinct factors of length `n`; and condition (II) fails for the zero translations, these `A`
and `B`, and `η = 1`. -/
theorem theoremA_b.{u, v} {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
    (G : SlopeGraph.{u, v} V E) :
    ¬ G.CondI → ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      (∀ K n : ℕ, 2 ≤ K → K ≤ n →
        ∃ (W : List E) (x : ℕ → ℕ), W.length = K * n ∧ G.IsWalk W ∧
          G.States (fun _ => 0) W (fun i => (x i : ℚ)) ∧
          ((x 0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n : ℝ)) ∧
          (∀ i, i ≤ K * n → 2 ^ n ≤ x i) ∧
          (factorCount W n : ℝ) ≤ A * (n : ℝ)) ∧
      ¬ G.CondIIAt (fun _ => 0) A B 1 := by
  exact fun hI => G.few_factors_of_not_condI hI

/-- **Theorem A**, as one statement, for every finite directed multigraph `G` with positive
rational slopes (loops and parallel edges allowed, strong connectivity not assumed), given the
two published theorems `SUnitFiniteness` and `SchlickeweiSubspace`. First, conditions (I) and
(II) are equivalent. Second, if (I) fails there are reals `A ≥ 1` and `B ≥ 1` such that, for all
integers `K ≥ 2` and `n ≥ K`, some walk `W` of length `K * n` carries states `x 0, …, x (K * n)`
for the zero translations that are natural numbers with `x 0 ≤ 2 ^ (B * n)` and
`x i ≥ 2 ^ n` for every `0 ≤ i ≤ K * n` (so all of them are positive integers), and
`W` has at most `A * n` distinct factors of length `n`; and condition (II) fails for the zero
translations, these `A` and `B`, and `η = 1`. -/
theorem theoremA.{u, v} (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
    (G : SlopeGraph.{u, v} V E) :
    (G.CondI ↔ G.CondII) ∧
    (¬ G.CondI → ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      (∀ K n : ℕ, 2 ≤ K → K ≤ n →
        ∃ (W : List E) (x : ℕ → ℕ), W.length = K * n ∧ G.IsWalk W ∧
          G.States (fun _ => 0) W (fun i => (x i : ℚ)) ∧
          ((x 0 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n : ℝ)) ∧
          (∀ i, i ≤ K * n → 2 ^ n ≤ x i) ∧
          (factorCount W n : ℝ) ≤ A * (n : ℝ)) ∧
      ¬ G.CondIIAt (fun _ => 0) A B 1) := by
  refine ⟨⟨theoremA_a hSU hST G, fun hII => ?_⟩, theoremA_b G⟩
  by_contra hI
  obtain ⟨A, B, hA, hB, -, hnot⟩ := theoremA_b G hI
  exact hnot (hII (fun _ => 0) A B 1 (by linarith) hB one_pos le_rfl)

/-- **Theorem B**, given the two published theorems `SUnitFiniteness` and `SchlickeweiSubspace`:
for every integer `b ≥ 2` with `b ≡ 2 (mod 4)` and every positive integer `x₀`, either
the `T_b`-orbit of `x₀` is eventually periodic (`T_b^[t] x₀ = T_b^[t'] x₀` for some `t < t'`), or
the number `P(n)` of distinct length-`n` words of its parity word satisfies `P(n) / n → ∞`. -/
theorem theoremB (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (b x₀ : ℕ) (hb : b % 4 = 2) (hx : 0 < x₀) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  exact theoremB_of_condII hb hx
    (theoremA_a hSU hST _ (digitGraph_condI hb))

/-- **Theorem B for the decimal map `T_10`**, given the two published theorems `SUnitFiniteness`
and `SchlickeweiSubspace`: for every positive integer `x₀`, either the `T_10`-orbit of `x₀` is
eventually periodic, or the number `P(n)` of distinct length-`n` words of its parity word
satisfies `P(n) / n → ∞`. This covers every orbit, among them those that pass infinitely often
between multiples of `5` and states congruent to `1` modulo `5`. -/
theorem theoremB_decimal (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (x₀ : ℕ) (hx : 0 < x₀) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap 10)^[t] x₀ = (lastDigitMap 10)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (parityComplexity 10 x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  exact theoremB hSU hST 10 x₀ rfl hx

end CycleProductsFactorComplexityAffineWalks
