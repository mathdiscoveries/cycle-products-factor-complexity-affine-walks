/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SystemDef
public import CycleProductsFactorComplexityAffineWalks.NsFinal

/-!
# There is no system (Section 9)

Proposition 9.1 of the written proof, from finiteness for `S`-unit equations and the Subspace
Theorem. The proof is in the modules `Ns*` (see `NsFinal`); it replaces the successive
extractions of subsequences by limits along one nonprincipal ultrafilter on the index set.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

/-- Proposition 9.1. -/
theorem no_system (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (sys : System S) : False :=
  Ns.false_of_system hSU hST hS sys

end CycleProductsFactorComplexityAffineWalks
