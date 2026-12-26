/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Component
public import CycleProductsFactorComplexityAffineWalks.SystemDef
public import CycleProductsFactorComplexityAffineWalks.SyFinal

/-!
# Proposition 8.2: the existence of a system (Sections 5–8)

Proposition 8.2 of the written proof: on a finite graph satisfying (I), with `A > 0`,
`1 ≤ B ≤ B₁` and `0 < η ≤ 1`, a counterexample sequence in one component gives a system over some
finite set of primes.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Proposition 8.2. -/
theorem exists_system [Fintype V] [Fintype E] [DecidableEq E] (G : SlopeGraph.{u, v} V E)
    (hI : G.CondI) (w : V) (b : E → ℚ) {A B B₁ η : ℝ} (hA : 0 < A) (hB : 1 ≤ B)
    (hBB : B ≤ B₁) (hη : 0 < η) (hη1 : η ≤ 1) (D : G.CompSeq w b A B B₁ η) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ Nonempty (System S) :=
  exists_system_of_compSeq G hI w b hA hB hBB hη hη1 D

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
