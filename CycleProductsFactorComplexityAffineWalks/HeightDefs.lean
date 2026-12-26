/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Heights, `S`-integers and positive `S`-units

The notions of Section 3.1 of the written proof. For a finite set `S` of primes (the set `S_f`
of the written proof; the infinite place is implicit):

* `height x = max(|N|, D)` for `x = N / D` in lowest terms (`H(x)`, with `H(0) = 1`);
* `IsSInt S x`: every prime factor of the denominator of `x` lies in `S` (`x ∈ ℤ_S`);
* `IsSUnit S x`: `x > 0` and every prime factor of its numerator and denominator lies in `S`
  (`x ∈ U_S^+`).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

/-- The height `H(x) = max(|N|, D)` of `x = N / D` in lowest terms; `H(0) = 1`. -/
def height (x : ℚ) : ℕ := max x.num.natAbs x.den

/-- `x ∈ ℤ_S`: every prime dividing the denominator of `x` lies in `S`. -/
def IsSInt (S : Finset ℕ) (x : ℚ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S

/-- `x ∈ U_S^+`: `x` is positive and every prime dividing its numerator or its denominator
lies in `S`. -/
def IsSUnit (S : Finset ℕ) (x : ℚ) : Prop :=
  0 < x ∧ ∀ p : ℕ, p.Prime → (p ∣ x.num.natAbs ∨ p ∣ x.den) → p ∈ S

end CycleProductsFactorComplexityAffineWalks
