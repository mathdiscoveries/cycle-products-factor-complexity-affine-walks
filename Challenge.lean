/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Relation
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Integer cycle products and the factor complexity of affine walks (statement)

Statements of Theorem A (conditions (I) and (II) are equivalent for every finite directed multigraph
with positive rational slopes; its parts (a) and (b)) and of Theorem B (every orbit of positive
integers under a last-digit map `T_b` with `b ≥ 2` and `b ≡ 2 (mod 4)` is eventually periodic or has
superlinear parity complexity, in general and for `b = 10`). The definitions are those of
`CycleProductsFactorComplexityAffineWalks/Defs.lean`, word for word.

Theorem A(b) is stated with no hypothesis. Theorem A, Theorem A(a) and the two forms of
Theorem B take as hypotheses two published theorems that Mathlib does not contain:
`SUnitFiniteness` (Theorem 1.1 of Evertse, Schlickewei and Schmidt (2002), for `ℚ`) and
`SchlickeweiSubspace` (Schlickewei's `p`-adic Subspace Theorem over `ℚ`, Theorem 2.3 in Bilu's
Bourbaki survey (2008), for rational coefficients). The proofs here are placeholders.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

/-- A directed multigraph with vertex type `V` and edge type `E`: every edge `e` has a source
`src e`, a target `tgt e` and a slope `slope e`, a positive rational. Loops (`src e = tgt e`) and
parallel edges are allowed. Finiteness of `V` and `E` is assumed separately where it is needed. -/
structure SlopeGraph.{u, v} (V : Type u) (E : Type v) where
  /-- The source of an edge. -/
  src : E → V
  /-- The target of an edge. -/
  tgt : E → V
  /-- The slope `a_e` of an edge. -/
  slope : E → ℚ
  /-- Every slope is positive. -/
  slope_pos : ∀ e, 0 < slope e

namespace SlopeGraph

/-- A word `W = e₀ e₁ ⋯ e_{m-1}` of edges is a walk if the target of each edge is the source of
the next one, `tgt eᵢ = src eᵢ₊₁` for `0 ≤ i < m - 1`. The empty word and every one-letter word
are walks. -/
def IsWalk.{u, v} {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (W : List E) : Prop :=
  W.IsChain fun e f => G.tgt e = G.src f

/-- A simple cycle: a nonempty closed walk `C = e₀ ⋯ e_{m-1}` (the target of its last edge is
the source of its first edge) whose vertices `src e₀, …, src e_{m-1}` are pairwise distinct.
Cyclic rotations of one simple cycle are different words here; they have the same edges and
the same slope product. -/
def IsSimpleCycle.{u, v} {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (C : List E) :
    Prop :=
  C ≠ [] ∧ G.IsWalk C ∧ (C.map G.src).Nodup ∧ C.getLast?.map G.tgt = C.head?.map G.src

/-- `G.Reach x y`: the vertex `y` can be reached from `x` by a walk (of length `0` when
`x = y`). -/
def Reach.{u, v} {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a c => ∃ e, G.src e = a ∧ G.tgt e = c) x y

/-- `G.States b W x`: the rationals `x 0, …, x m` are states along the walk `W = e₀ ⋯ e_{m-1}`
for the translations `b`, that is `x (i + 1) = a_{eᵢ} * x i + b eᵢ` for `0 ≤ i < m`. The values
`x i` for `i > m` play no role. -/
def States.{u, v} {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) (b : E → ℚ) (W : List E)
    (x : ℕ → ℚ) : Prop :=
  ∀ i (h : i < W.length), x (i + 1) = G.slope (W[i]'h) * x i + b (W[i]'h)

/-- Condition (I): no strongly connected component of `G` contains a nonempty finite multiset of
simple cycles whose product of slopes is an integer. A cycle lies in the component of a vertex
`w` when each of its vertices is reachable from `w` and reaches `w`; the product over the
multiset counts multiplicities, and the slope of a cycle is the product of the slopes of its
edges. -/
def CondI.{u, v} {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E) : Prop :=
  ¬ ∃ (w : V) (S : Multiset (List E)), S ≠ 0 ∧
    (∀ C ∈ S, G.IsSimpleCycle C ∧ ∀ e ∈ C, G.Reach w (G.src e) ∧ G.Reach (G.src e) w) ∧
    ∃ z : ℤ, (S.map fun C => (C.map G.slope).prod).prod = (z : ℚ)

end SlopeGraph

/-- `factorCount W n = p_W(n)`, the number of distinct factors (blocks of `n` consecutive
letters) of length `n` of the finite word `W`. It is `0` when `n > W.length`, and `1` when
`n = 0`. -/
def factorCount.{v} {E : Type v} [DecidableEq E] (W : List E) (n : ℕ) : ℕ :=
  ((Finset.range (W.length + 1 - n)).image fun i => (W.drop i).take n).card

namespace SlopeGraph

/-- Condition (II) for fixed translations `b` and fixed reals `A`, `B`, `η`: there are integers
`K ≥ 2` and `n₀ ≥ 1` such that, for every integer `n ≥ n₀`, every walk `W` of length `K * n` and
all rational states `x 0, …, x (K * n)` along `W` with `|x 0| ≤ 2 ^ (B * n)` and, for every
`0 ≤ i ≤ K * n`, `|x i| ≥ 2 ^ (η * n)` and `den (x i) ≤ 2 ^ (B * n)`, the walk has more than
`A * n` distinct factors of length `n`. -/
def CondIIAt.{u, v} {V : Type u} {E : Type v} [DecidableEq E] (G : SlopeGraph.{u, v} V E)
    (b : E → ℚ) (A B η : ℝ) : Prop :=
  ∃ K n₀ : ℕ, 2 ≤ K ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (W : List E) (x : ℕ → ℚ),
    W.length = K * n → G.IsWalk W → G.States b W x →
    |((x 0 : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (B * (n : ℝ)) →
    (∀ i, i ≤ K * n → (2 : ℝ) ^ (η * (n : ℝ)) ≤ |((x i : ℚ) : ℝ)| ∧
      (((x i).den : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B * (n : ℝ))) →
    A * (n : ℝ) < (factorCount W n : ℝ)

/-- Condition (II): `G.CondIIAt b A B η` holds for all rational translations `b` and all reals
`A > 0`, `B ≥ 1` and `0 < η ≤ 1`. -/
def CondII.{u, v} {V : Type u} {E : Type v} [DecidableEq E] (G : SlopeGraph.{u, v} V E) : Prop :=
  ∀ (b : E → ℚ) (A B η : ℝ), 0 < A → 1 ≤ B → 0 < η → η ≤ 1 → G.CondIIAt b A B η

end SlopeGraph

/-- The last-digit map `T_b`: `T_b x = x / 2` for even `x`, and `T_b x = ((x mod b) * x + 1) / 2`
for odd `x`, where `x mod b ∈ {0, …, b - 1}`. It is meant for even `b ≥ 2` and positive `x`;
then `x mod b` is odd for odd `x`, the division is exact, and `T_b` maps positive integers to
positive integers. -/
def lastDigitMap (b x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else ((x % b) * x + 1) / 2

/-- `parityComplexity b x₀ n = P(n)`: the number of distinct words `εₜ εₜ₊₁ ⋯ εₜ₊ₙ₋₁` (`t ≥ 0`) in
the parity word of the `T_b`-orbit of `x₀`, where `εₜ = xₜ mod 2` and `xₜ = T_b^[t] x₀`. A word
of length `n` is a function `Fin n → ℕ`. Every letter is `0` or `1`, so the set of these words
is finite and `Set.ncard` counts it. -/
noncomputable def parityComplexity (b x₀ n : ℕ) : ℕ :=
  Set.ncard (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2)

/-- Finiteness of nondegenerate solutions of `S`-unit equations over `ℚ`, the published theorem
taken as an input. For every finite set `S` of natural numbers, every `n` and all nonzero
rationals `a 0, …, a (n - 1)`, there are only finitely many tuples `u` of rationals such that
each `u i` is nonzero and every prime dividing its numerator or its denominator lies in `S`
(that is, `u i` is an `S`-unit), `∑ a i * u i = 1`, and no subsum `∑_{i ∈ I} a i * u i` over a
nonempty set `I` of indices vanishes. This is the case `K = ℚ`, `Γ = (S-units)ⁿ` (a group of
finite rank) of Theorem 1.1 of Evertse, Schlickewei and Schmidt (2002), which bounds the number
of such solutions by `exp ((6n)^(3n) (r + 1))` for a group `Γ` of rank `r`. -/
def SUnitFiniteness : Prop :=
  ∀ (S : Finset ℕ) (n : ℕ) (a : Fin n → ℚ), (∀ i, a i ≠ 0) →
    {u : Fin n → ℚ | (∀ i, u i ≠ 0 ∧
        ∀ p : ℕ, p.Prime → p ∣ (u i).num.natAbs ∨ p ∣ (u i).den → p ∈ S) ∧
      ∑ i, a i * u i = 1 ∧ ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * u i ≠ 0}.Finite

/-- Schlickewei's `p`-adic Subspace Theorem over `ℚ`, the published theorem taken as an input,
for linear forms with rational coefficients. Let `S` be a finite set of primes and `m ≥ 2`. At
the infinite place take `m` linearly independent linear forms `L₀ i (X) = ∑ⱼ L₀ i j * Xⱼ`, and at
each `p ∈ S` take `m` linearly independent linear forms `L p i`. Then for every real `ε > 0` the
nonzero integer vectors `x ∈ ℤᵐ` with
`∏ᵢ |L₀ i (x)| * ∏_{p ∈ S} ∏ᵢ |L p i (x)|_p ≤ (maxⱼ |xⱼ|) ^ (-ε)`
lie in the union of finitely many proper `ℚ`-linear subspaces of `ℚᵐ`. Here `|·|_p` is the
`p`-adic absolute value `padicNorm p`. -/
def SchlickeweiSubspace : Prop :=
  ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m : ℕ, 2 ≤ m →
    ∀ (L₀ : Fin m → Fin m → ℚ) (L : ℕ → Fin m → Fin m → ℚ),
      LinearIndependent ℚ L₀ → (∀ p ∈ S, LinearIndependent ℚ (L p)) →
      ∀ ε : ℝ, 0 < ε →
        ∃ T : Finset (Submodule ℚ (Fin m → ℚ)), (∀ U ∈ T, U ≠ ⊤) ∧
          ∀ x : Fin m → ℤ, x ≠ 0 →
            (∏ i, |((∑ j, L₀ i j * (x j : ℚ) : ℚ) : ℝ)|) *
                ∏ p ∈ S, ∏ i, ((padicNorm p (∑ j, L p i j * (x j : ℚ)) : ℚ) : ℝ) ≤
              ((Finset.univ.sup fun j => (x j).natAbs : ℕ) : ℝ) ^ (-ε) →
            ∃ U ∈ T, (fun j => (x j : ℚ)) ∈ U

open Filter

/-! ## Statements -/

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
  sorry

/-- **Theorem A(a)**: for every finite directed multigraph `G` with positive rational slopes,
given the two published theorems `SUnitFiniteness` and `SchlickeweiSubspace`, condition (I)
implies condition (II). -/
theorem theoremA_a.{u, v} (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
    (G : SlopeGraph.{u, v} V E) :
    G.CondI → G.CondII := by
  sorry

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
  sorry

/-- **Theorem B**, given the two published theorems `SUnitFiniteness` and `SchlickeweiSubspace`:
for every integer `b ≥ 2` with `b ≡ 2 (mod 4)` and every positive integer `x₀`, either
the `T_b`-orbit of `x₀` is eventually periodic (`T_b^[t] x₀ = T_b^[t'] x₀` for some `t < t'`), or
the number `P(n)` of distinct length-`n` words of its parity word satisfies `P(n) / n → ∞`. -/
theorem theoremB (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (b x₀ : ℕ) (hb : b % 4 = 2) (hx : 0 < x₀) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  sorry

/-- **Theorem B for the decimal map `T_10`**, given the two published theorems `SUnitFiniteness`
and `SchlickeweiSubspace`: for every positive integer `x₀`, either the `T_10`-orbit of `x₀` is
eventually periodic, or the number `P(n)` of distinct length-`n` words of its parity word
satisfies `P(n) / n → ∞`. This covers every orbit, among them those that pass infinitely often
between multiples of `5` and states congruent to `1` modulo `5`. -/
theorem theoremB_decimal (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (x₀ : ℕ) (hx : 0 < x₀) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap 10)^[t] x₀ = (lastDigitMap 10)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (parityComplexity 10 x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  sorry

end CycleProductsFactorComplexityAffineWalks
