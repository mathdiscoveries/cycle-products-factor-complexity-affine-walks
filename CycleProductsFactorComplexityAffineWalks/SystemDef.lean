/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.HeightDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Systems (Definition 8.1)

The Lean variant of Definition 8.1 of the written proof, with the index set `𝕀` reindexed by `ℕ`.
The two bounds of (S3) are required, for each fixed `j` and `ε > 0`, for all large `i`; (S1), (S2),
(S4) and (S5) are required at every index. Coordinates are indexed by `Fin (m + 1)`, coordinate `0`
being `Y_0`, and the indices `φ_j`, `ψ_j` also range over `Fin (m + 1)`, so they may be `0`. The
structure allows any finite set `S` of natural numbers. The theorem `no_system` separately assumes
that every member of `S` is prime.
Proposition 8.2 builds a system from a counterexample sequence on a finite graph satisfying (I),
with `A > 0`, `1 ≤ B ≤ B₁` and `0 < η ≤ 1`; Proposition 9.1 shows, from `SUnitFiniteness` and
`SchlickeweiSubspace`, that no system over a finite set of primes exists.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

open Finset Filter

/-- A system over the finite set `S` (Definition 8.1, in the variant described above). -/
structure System (S : Finset ℕ) where
  /-- The scale `k_i`. -/
  k : ℕ → ℕ
  one_le_k : ∀ i, 1 ≤ k i
  tendsto_k : Tendsto k atTop atTop
  /-- The number `𝗆` of coordinates besides `Y_0`. -/
  m : ℕ
  /-- The coordinates `Y_0, …, Y_𝗆`, in `ℤ_S`, with `Y_0 ≠ 0`. -/
  Y : ℕ → Fin (m + 1) → ℚ
  Y_sint : ∀ i ι, IsSInt S (Y i ι)
  Y_zero_ne : ∀ i, Y i 0 ≠ 0
  /-- The number `N_i` of terms, with `N_i → ∞`. -/
  N : ℕ → ℕ
  tendsto_N : Tendsto N atTop atTop
  /-- The multipliers `M_0, …, M_{N_i}`, positive `S`-units. -/
  M : ℕ → ℕ → ℚ
  M_sunit : ∀ i j, j ≤ N i → IsSUnit S (M i j)
  /-- The indices `φ_j` and `ψ_j`. -/
  φ : ℕ → ℕ → Fin (m + 1)
  ψ : ℕ → ℕ → Fin (m + 1)
  /-- The remainders `ξ_N`. -/
  ξ : ℕ → ℕ → ℚ
  /-- The constants of (S2)–(S5). -/
  C₀ : ℝ
  C' : ℕ → ℝ
  η : ℝ
  c : ℝ
  Cs : ℝ
  Bs : ℝ
  lam : ℕ → ℝ
  η_pos : 0 < η
  c_pos : 0 < c
  lam_nonneg : ∀ p ∈ S, 0 ≤ lam p
  lam_sum_pos : 0 < ∑ p ∈ S, lam p
  /-- (S1) -/
  S1 : ∀ i, ∀ n ≤ N i, Y i 0 - ∑ j ∈ range n, M i j * Y i (φ i j) +
    ∑ j ∈ range n, M i (j + 1) * Y i (ψ i j) = M i n * ξ i n
  /-- (S2), coordinates -/
  S2Y : ∀ i ι, (height (Y i ι) : ℝ) ≤ (2 : ℝ) ^ (C₀ * (k i : ℝ))
  /-- (S2), multipliers -/
  S2M : ∀ i j, j ≤ N i → (height (M i j) : ℝ) ≤ (2 : ℝ) ^ (C' j * (k i : ℝ))
  /-- (S3), in the form: for every `j` and `ε > 0`, for all large `i`,
  `|M_j Y_{φ_j}| ≤ 2^{(-η+ε) k_i} |Y_0|` and `|M_{j+1} Y_{ψ_j}| ≤ 2^{(-η+ε) k_i} |Y_0|`. -/
  S3 : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    |((M i j * Y i (φ i j) : ℚ) : ℝ)| ≤ (2 : ℝ) ^ ((-η + ε) * (k i : ℝ)) * |((Y i 0 : ℚ) : ℝ)| ∧
    |((M i (j + 1) * Y i (ψ i j) : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ ((-η + ε) * (k i : ℝ)) * |((Y i 0 : ℚ) : ℝ)|
  /-- (S4) -/
  S4 : ∀ i j, j ≤ N i →
    c * (j : ℝ) * (k i : ℝ) - Cs ≤ ∑ p ∈ S, lam p * ((padicValRat p (M i j) : ℤ) : ℝ)
  /-- (S5) -/
  S5 : ∀ i n, n ≤ N i → ξ i n ≠ 0 → ∀ p ∈ S,
    -Bs * (k i : ℝ) ≤ ((padicValRat p (ξ i n) : ℤ) : ℝ)

end CycleProductsFactorComplexityAffineWalks
