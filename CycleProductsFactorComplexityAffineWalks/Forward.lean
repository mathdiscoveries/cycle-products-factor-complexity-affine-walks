/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Reduction
public import CycleProductsFactorComplexityAffineWalks.SystemExists
public import CycleProductsFactorComplexityAffineWalks.NoSystem

/-!
# Theorem A(a)

Section 10.1 of the written proof: assume (I) and a failure of (II); Lemma 4.2 gives a
counterexample sequence in one component, Proposition 8.2 a system, and Proposition 9.1 says
that no system exists.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- Theorem A(a), from Lemma 4.2 and Propositions 8.2 and 9.1. -/
theorem condII_of_condI (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace) [Fintype V]
    [Fintype E] [DecidableEq E] (G : SlopeGraph.{u, v} V E) (hI : G.CondI) : G.CondII := by
  intro b A B η hA hB hη hη1
  by_contra h
  obtain ⟨w, B₁, hBB, ⟨D⟩⟩ := G.exists_compSeq b hB h
  obtain ⟨S, hS, ⟨sys⟩⟩ := G.exists_system hI w b hA hB hBB hη hη1 D
  exact no_system hSU hST hS sys

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
