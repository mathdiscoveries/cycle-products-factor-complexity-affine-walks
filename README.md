# Integer cycle products decide superlinear factor complexity of affine walks on graphs with rational slopes (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Let `G` be a finite directed multigraph in which every edge `e` carries a positive rational slope
`a_e`. Given rational translations `b_e`, the states along a walk `e_0 e_1 … e_{m-1}` are rationals
`x_0, …, x_m` with `x_{i+1} = a_{e_i} x_i + b_{e_i}`. A factor of length `n` of a walk is a block of
`n` consecutive edges, and `p_W(n)` is the number of distinct ones.

- **Condition (I).** No strongly connected component of `G` contains a nonempty finite multiset of
  simple cycles whose product of slopes is an integer.
- **Condition (II).** For all translations and all reals `A > 0`, `B ≥ 1` and `0 < η ≤ 1` there are
  integers `K ≥ 2` and `n_0 ≥ 1` such that for every `n ≥ n_0`, every walk `W` of length `Kn` with
  states satisfying `|x_0| ≤ 2^(Bn)`, `|x_i| ≥ 2^(ηn)` and `den(x_i) ≤ 2^(Bn)` for all `i` has
  `p_W(n) > An`.

**Theorem A.** Conditions (I) and (II) are equivalent. (a) (I) implies (II). (b) If (I) fails, there
are reals `A ≥ 1` and `B ≥ 1` such that for all integers `K ≥ 2` and `n ≥ K` some walk of length
`Kn` has states for the zero translations that are positive integers, with `x_0 ≤ 2^(Bn)`, all states
at least `2^n`, and at most `An` factors of length `n`.

**Theorem B.** For an even integer `b ≥ 2` the last-digit map is `T_b(x) = x/2` for even `x` and
`T_b(x) = ((x mod b) x + 1)/2` for odd `x`. If `b ≡ 2 (mod 4)`, every orbit of `T_b` on the positive
integers is eventually periodic, or the number `P(n)` of distinct length-`n` blocks of its parity
word satisfies `P(n)/n → ∞`. This covers the decimal map `T_10`.

## Scope and Verified Claims

`Challenge.lean` states **5** theorems and `Solution.lean` proves **5 of 5**. There is no `sorry`
outside `Challenge.lean` and no `native_decide`, and the only axioms are `propext`,
`Classical.choice` and `Quot.sound`. Four of the theorems assume two published theorems that Mathlib
does not have; they are explicit hypotheses, described in `BARRIERS.md`:

- `SUnitFiniteness`: an equation `a_1 u_1 + … + a_n u_n = 1` in `S`-units of `ℚ` has only finitely
  many solutions with no vanishing subsum (Evertse 1984; van der Poorten and Schlickewei 1982;
  Evertse, Schlickewei and Schmidt 2002, Theorem 1.1).
- `SchlickeweiSubspace`: Schlickewei's `p`-adic Subspace Theorem for linear forms with rational
  coefficients and integer vectors (Schlickewei 1977; Bilu 2008, Theorem 2.3).

1. `OuroborosAvoidFiveBipartiDeepen43155.theoremA`: Theorem A, the equivalence of (I) and (II) and
   the walks of part (b). It assumes both hypotheses.
2. `OuroborosAvoidFiveBipartiDeepen43155.theoremA_a`: (I) implies (II). It assumes both hypotheses.
3. `OuroborosAvoidFiveBipartiDeepen43155.theoremA_b`: Theorem A(b), together with the failure of
   (II) for the zero translations, these `A` and `B`, and `η = 1`. It assumes neither hypothesis.
4. `OuroborosAvoidFiveBipartiDeepen43155.theoremB`: Theorem B for every integer `b ≥ 2` with
   `b ≡ 2 (mod 4)`. It assumes both hypotheses.
5. `OuroborosAvoidFiveBipartiDeepen43155.theoremB_decimal`: Theorem B for `b = 10`. It assumes both
   hypotheses.

The integers `K` and `n_0` of condition (II) are not computed: the proof is by contradiction and the
Subspace Theorem gives no bound. Theorem B does not decide which orbits are eventually periodic.

`Verify.lean` prints the axioms of 557 declarations: the 5 compared theorems, 514 other library
theorems, the 33 theorems of `Sanity.lean` and 5 structure projections.

## Layout

All library files are in `OuroborosAvoidFiveBipartiDeepen43155/`.

- `Challenge.lean`: the definitions and the five statements, on top of Mathlib only.
- `Solution.lean`: the same five statements, proved by the library.
- `Defs.lean`: graphs with slopes, walks, states, factors, conditions (I) and (II), the last-digit
  maps, and the two hypotheses.
- `Main.lean`: the five compared theorems.
- `Walks.lean`: walks between two given vertices.
- `Converse.lean`: Theorem A(b), with periodic walks over one block.
- `WtGordan.lean`, `WtCycles.lean`, `WtWeights.lean`, `WtGrowth.lean`, `Weights.lean`: Gordan's
  theorem over `ℚ`, erasing cycles, weights on the primes, and linear growth of a weighted valuation
  of the slope along walks in one component.
- `HeightDefs.lean`, `Heights.lean`: heights of rationals, `S`-integers and `S`-units, and the
  Subspace Theorem for `S`-integer vectors.
- `Component.lean`, `RdRuns.lean`, `Reduction.lean`: from a failure of (II) to long walks with few
  factors in one component.
- `SystemDef.lean`: the arithmetic system to which such walks lead.
- `SyPeriods.lean`, `SyFactors.lean`, `SyRuns.lean`, `SyShapes.lean`, `SyBranches.lean`,
  `SyScale.lean`, `SyBoundary.lean`, `SyGroups.lean`, `SyList.lean`, `SyCoords.lean`,
  `SyAssembly.lean`, `SyFinal.lean`, `SystemExists.lean`: periods, the graph of factors of order `k`,
  runs of short arcs, inverse branches, and the construction of the system.
- `NsBasic.lean`, `NsMono.lean`, `NsRate.lean`, `NsBasis.lean`, `NsLead.lean`, `NsLaurent.lean`,
  `NsForms.lean`, `NsVal.lean`, `NsFinal.lean`, `NoSystem.lean`: no system exists. This is where the
  two hypotheses are used.
- `Forward.lean`: Theorem A(a).
- `LastDigit.lean`: the digit graph of `T_b` and Theorem B from condition (II).
- `WtCriterion.lean`, `WtCertificates.lean`: (I) holds exactly when each strongly connected component
  has its own positive integer weights `λ_p` on the primes `p` of the slopes with
  `∑_p λ_p v_p(1/a(C)) ≥ 1` for every simple cycle `C` in that component, where `a(C)` is the
  product of the slopes of `C`. For each component, two rational linear programs of which exactly
  one is feasible: one when the component satisfies (I), the other when it does not.
- `DigitWords.lean`: the two alternatives of Theorem B exclude each other, the bases divisible by 4,
  and the same growth for the words of last digits, for every even base (Proposition 11.6). That
  proposition assumes the two published theorems.
- `Examples.lean`, `ExampleDecimal.lean`: Examples 1.7–1.10 and Example 11.4 of the written proof.
- `Sanity.lean`: for every definition of the statements a test that holds and one that fails, and
  witnesses for the hypotheses of the theorems. The two published theorems `SUnitFiniteness` and
  `SchlickeweiSubspace` are left out of both.
- `Verify.lean`: prints the axioms of the compared theorems and of the library.
- `BARRIERS.md`: the status of each theorem and of the two hypotheses.
- `sources/`: the statement, the written proof, the claims, the literature search, and the map from
  the written proof to the Lean proof.

## Prior Work and Antecedents

- Jan-Hendrik Evertse, Hans Peter Schlickewei, Wolfgang M. Schmidt, *[Linear equations in variables which lie in a multiplicative group](https://arxiv.org/abs/math/0409604)*, Annals of Mathematics 155 (2002), 807–836, Theorem 1.1. The finiteness of nondegenerate solutions. Its case for `S`-units of `ℚ` is the hypothesis `SUnitFiniteness`.
- Jan-Hendrik Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), 225–244. The finiteness theorem for nondegenerate `S`-unit equations.
- Alfred J. van der Poorten, Hans Peter Schlickewei, *The growth conditions for recurrence sequences*, Macquarie University Mathematics Report 82-0041 (1982). The same finiteness theorem.
- Yuri F. Bilu, *[The many faces of the Subspace Theorem (after Adamczewski, Bugeaud, Corvaja, Zannier...)](https://arxiv.org/abs/0907.2098)*, Séminaire Bourbaki, Exposé 967, Astérisque 317 (2008), 1–38, Theorems 2.3 and 2.5. Schlickewei's `p`-adic Subspace Theorem, the hypothesis `SchlickeweiSubspace`.
- Hans Peter Schlickewei, *The p-adic Thue–Siegel–Roth–Schmidt theorem*, Archiv der Mathematik 29 (1977), 267–270. The `p`-adic Subspace Theorem.
- Enrico Bombieri, Walter Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006), Chapter 7. A proof of the Subspace Theorem with finitely many places.
- N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, Proceedings of the American Mathematical Society 16 (1965), 109–114. A word with periods `p` and `q` that is long enough has period `gcd(p, q)`. The package uses Mathlib's form of this theorem, on intervals of length at least `p + q`.
- P. Gordan, *[Ueber die Auflösung linearer Gleichungen mit reellen Coefficienten](https://zbmath.org/2717805)*, Mathematische Annalen 6 (1873), 23–28. Gordan's theorem of the alternative, proved here over `ℚ`. Only the review was read.
- L. Weaver, *[Finite descent and superlinear factor complexity in rational Collatz dynamics](https://rstation.ai/problems/collatz/papers/173)*, rStation Paper 173, version 1 (2026). The closest earlier result found: the shortcut Collatz map, one vertex with loops of slopes 1/2 and 3/2, at one length `n` for each rational start.
- Ralf Stephan, *[Superlinear complexity of the (3/2)^n steering word](https://arxiv.org/abs/2607.11648)*, Theorem 1.1. The rounding word of the powers of 3/2, an instance of Theorem A on one vertex with five loops of slope 3/2.
- Ralf Stephan, *[Transcendence criteria for the minimal word of the rational base 3/2](https://arxiv.org/abs/2609.19007)*, Theorem C and Theorem 5.9. The minimal word of ceiling iteration of 3x/2, with a rationality assumption on its growth constant.
- Ralf Stephan, *[The exponent 1/4 in three complexity bounds: integer bases, continued fractions, and the (3/2)^n steering word](https://arxiv.org/abs/2610.30937)*, Theorem 1.3. A sharper bound for the steering word along a subsequence of lengths.
- Bastián Espinoza, *[The structure of low complexity subshifts](https://arxiv.org/abs/2305.03096)*, Theorems 1, 2 and 4. Minimal subshifts of complexity that is not superlinear.
- Boris Adamczewski, Yann Bugeaud, *[On the complexity of algebraic numbers I. Expansions in integer bases](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf)*, Annals of Mathematics 165 (2007), 547–565, Theorem 1. Superlinear complexity of the digits of irrational algebraic numbers, from the Subspace Theorem.

## Verification

```sh
lake exe cache get
lake build OuroborosAvoidFiveBipartiDeepen43155 OuroborosAvoidFiveBipartiDeepen43155.Sanity Solution
lake env lean OuroborosAvoidFiveBipartiDeepen43155/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/cycle-products-factor-complexity-affine-walks

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
