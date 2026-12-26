# Formalization Status (`CycleProductsFactorComplexityAffineWalks`)

**Remaining barriers: 0 of 5 compared theorems. External hypotheses: 2.**

All five compared theorems are proved. The only axioms are `propext`, `Classical.choice` and
`Quot.sound`, there is no `sorry` outside `Challenge.lean`, and there is no `native_decide`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `theoremA` | proved from the published theorems `SUnitFiniteness` and `SchlickeweiSubspace` | `Main` |
| 2 | `theoremA_a` | proved from the published theorems `SUnitFiniteness` and `SchlickeweiSubspace` | `Forward` |
| 3 | `theoremA_b` | proved (unconditional) | `Converse` |
| 4 | `theoremB` | proved from the published theorems `SUnitFiniteness` and `SchlickeweiSubspace` | `LastDigit` |
| 5 | `theoremB_decimal` | proved from the published theorems `SUnitFiniteness` and `SchlickeweiSubspace` | `Main` |

Both hypotheses are used only in the proof that no arithmetic system exists (`no_system` in
`NoSystem`, via `Ns.false_of_system` in `NsFinal`), and `SchlickeweiSubspace` also in
`subspace_sint` (`Heights`), which that proof applies. Theorem A uses them through Theorem A(a), and
Theorem B uses them because it applies Theorem A(a) to the digit graph of `T_b`. Proposition 11.6 of
the written proof (`digitComplexity_tendsto` in `DigitWords`), which is not a compared theorem,
assumes both for the same reason: it applies Theorem A(a) to a graph with one vertex.

## The external hypothesis `SUnitFiniteness`

*For a finite set `S` of primes and nonzero rationals `a_1, …, a_n`, the equation
`a_1 u_1 + … + a_n u_n = 1` has only finitely many solutions in `S`-units `u_i` of `ℚ` with no
vanishing subsum.* This is the case `K = ℚ` and `Γ = (U_S)^n` of Theorem 1.1 in J.-H. Evertse,
H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative
group*, Annals of Mathematics 155 (2002), 807–836 (arXiv:math/0409604). The finiteness over number
fields is due to J.-H. Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53
(1984), 225–244, and to A. J. van der Poorten and H. P. Schlickewei (1982).

- **Why it is not proved here.** Its proofs rest on the Subspace Theorem, which Mathlib does not
  have.
- **What it is used for.** In `Ns.indep` (independence of monomials with distinct classes): a nonempty
  finite sum of monomials with pairwise distinct classes and nonzero rational coefficients is nonzero
  for almost every index with respect to a fixed nonprincipal ultrafilter on `ℕ`.
- **What does not depend on it.** Theorem A(b), the reduction to one component, and the construction
  of the arithmetic system from walks with few factors.
- **What would remove it.** A Lean proof of the theorem for `S`-units of `ℚ`.

## The external hypothesis `SchlickeweiSubspace`

*Schlickewei's `p`-adic Subspace Theorem over `ℚ`.* For a finite set `S` of primes, `m ≥ 2`, a
family of `m` linearly independent linear forms in `m` variables with rational coefficients at the
infinite place and another such family at each `p ∈ S`, and `ε > 0`, the nonzero integer vectors at
which the product of all the absolute values of the forms is at most `(max_j |x_j|)^(-ε)` lie in
finitely many proper subspaces. This is Theorem 2.3 in Yu. F. Bilu, *The many faces of the Subspace
Theorem*, Séminaire Bourbaki, Exposé 967, Astérisque 317 (2008), 1–38 (arXiv:0907.2098), for
rational forms; the number-field form is Bilu's Theorem 2.5, from H. P. Schlickewei, *The p-adic
Thue–Siegel–Roth–Schmidt theorem*, Archiv der Mathematik 29 (1977), 267–270. A proof is in E.
Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Chapter 7.

- **Why it is not proved here.** Its proof is a long argument in Diophantine approximation and the
  geometry of numbers that Mathlib does not have.
- **What it is used for.** In `subspace_sint`, which extends it to vectors of `S`-integers. This is
  used for the real rates (`Ns.rate_reduced`), for the adapted basis (`Ns.exists_adapted`) and for the
  final contradiction (`Ns.forms_contra`).
- **What does not depend on it.** The same as for `SUnitFiniteness`.
- **What would remove it.** A Lean proof of the Subspace Theorem with finitely many places over `ℚ`.

## What the proof does not give

The integers `K` and `n_0` of condition (II) are not computed. The proof argues by contradiction
along a nonprincipal ultrafilter, and the cited form of the Subspace Theorem gives no
bound for the exceptional subspaces.
