/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One component and a counterexample sequence in it

`G.InComp w e`: both ends of the edge `e` lie in the strongly connected component of `w`, so
`e` is an edge of the graph `H` of that component (Section 0.1 of the written proof).

`CompSeq G w b A B B₁ η` is the output of Lemma 4.2 and the standing hypothesis (H3) of
Section 6.1: for every scale `i : ℕ`, an integer `n i ≥ 2`, a walk `W i` of length `T i ≥ 1`
in the component of `w`, and states `x i` along it, with `n i → ∞`, `T i / n i → ∞`, and
(R1)–(R3). The index set `𝕀` of the written proof is reindexed by `ℕ`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Filter

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Both ends of `e` lie in the strongly connected component of `w`. -/
def InComp (G : SlopeGraph.{u, v} V E) (w : V) (e : E) : Prop :=
  G.Reach w (G.src e) ∧ G.Reach (G.src e) w ∧ G.Reach w (G.tgt e) ∧ G.Reach (G.tgt e) w

/-- A counterexample sequence in the component of `w` (Lemma 4.2 and (H3)): walks `W i` of
length `T i` using only edges of the component, states `x i` along them for the translations
`b`, and (R1) `|x_0| ≤ 2^{B₁ n}`, (R2) `|x_s| ≥ 2^{η n}` and `den(x_s) ≤ 2^{B n}` for
`s ≤ T`, (R3) `p_W(n) ≤ A n`. -/
structure CompSeq [DecidableEq E] (G : SlopeGraph.{u, v} V E) (w : V) (b : E → ℚ)
    (A B B₁ η : ℝ) where
  /-- The factor length `n_i`. -/
  n : ℕ → ℕ
  /-- The length `T_i` of the walk. -/
  T : ℕ → ℕ
  /-- The walk `w^{(i)}`. -/
  W : ℕ → List E
  /-- The states `x^{(i)}_s`. -/
  x : ℕ → ℕ → ℚ
  two_le_n : ∀ i, 2 ≤ n i
  tendsto_n : Tendsto n atTop atTop
  one_le_T : ∀ i, 1 ≤ T i
  tendsto_T_div : Tendsto (fun i => (T i : ℝ) / (n i : ℝ)) atTop atTop
  length_W : ∀ i, (W i).length = T i
  isWalk : ∀ i, G.IsWalk (W i)
  inComp : ∀ i, ∀ e ∈ W i, G.InComp w e
  states : ∀ i, G.States b (W i) (x i)
  /-- (R1) -/
  R1 : ∀ i, |((x i 0 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (B₁ * (n i : ℝ))
  /-- (R2) -/
  R2 : ∀ i s, s ≤ T i → (2 : ℝ) ^ (η * (n i : ℝ)) ≤ |((x i s : ℚ) : ℝ)| ∧
    (((x i s).den : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n i : ℝ))
  /-- (R3) -/
  R3 : ∀ i, (factorCount (W i) (n i) : ℝ) ≤ A * (n i : ℝ)

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
