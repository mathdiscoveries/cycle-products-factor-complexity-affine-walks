# Cycle products and factor complexity of affine walks (Lean 4)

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
`Classical.choice` and `Quot.sound`. None of the five takes a published theorem as a hypothesis. Four of
them rest on two published theorems that Mathlib does not have, and `Published.lean` proves both from
the Lean library github.com/rwst/Subspace-Theorems (see "Code from Subspace-Theorems" below):

- `SUnitFiniteness`: for finite `S` and fixed nonzero rational coefficients, the equation
  `a_1 u_1 + … + a_n u_n = 1` in `S`-units of `ℚ` has only finitely many solutions with
  no vanishing nonempty subsum (Evertse 1984; van der Poorten and Schlickewei 1982;
  Evertse, Schlickewei and Schmidt 2002, Theorem 1.1). Proved as `sUnitFiniteness`.
- `SchlickeweiSubspace`: Schlickewei's `p`-adic Subspace Theorem for linear forms with rational
  coefficients and integer vectors (Schlickewei 1977; Bilu 2008, Theorem 2.3). Proved as
  `schlickeweiSubspace`.

1. `CycleProductsFactorComplexityAffineWalks.theoremA`: Theorem A, the equivalence of (I) and (II) and
   the walks of part (b).
2. `CycleProductsFactorComplexityAffineWalks.theoremA_a`: (I) implies (II).
3. `CycleProductsFactorComplexityAffineWalks.theoremA_b`: Theorem A(b), together with the failure of
   (II) for the zero translations, these `A` and `B`, and `η = 1`. It does not use the two
   published theorems.
4. `CycleProductsFactorComplexityAffineWalks.theoremB`: Theorem B for every integer `b ≥ 2` with
   `b ≡ 2 (mod 4)`.
5. `CycleProductsFactorComplexityAffineWalks.theoremB_decimal`: Theorem B for `b = 10`.

The integers `K` and `n_0` of condition (II) are not computed: the proof is by contradiction and the
Subspace Theorem gives no bound. Theorem B does not decide which orbits are eventually periodic.

`Verify.lean` prints the axioms of 2479 declarations: the 5 compared theorems, the 2 published
theorems of `Published.lean`, 529 other library theorems, the 33 theorems of `Sanity.lean`, 5
structure projections, and the 1905 declarations of `ArithmeticHeights/` and
`DiophantineApproximation/`.

## Layout

The affine walk library is in `CycleProductsFactorComplexityAffineWalks/`.

- `Challenge.lean`: the definitions and the five statements, on top of Mathlib only.
- `Solution.lean`: the same five statements, proved by the library.
- `Defs.lean`: graphs with slopes, walks, states, factors, conditions (I) and (II), the last-digit
  maps, and the statements `SUnitFiniteness` and `SchlickeweiSubspace` of the two published
  theorems.
- `Published.lean`: proofs of `SUnitFiniteness` and `SchlickeweiSubspace` from
  github.com/rwst/Subspace-Theorems.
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
  two published theorems are used; these files take them as arguments, and `Main.lean` passes the
  proofs of `Published.lean`.
- `Forward.lean`: Theorem A(a).
- `LastDigit.lean`: the digit graph of `T_b` and Theorem B from condition (II).
- `WtCriterion.lean`, `WtCertificates.lean`: (I) holds exactly when each strongly connected component
  has its own positive integer weights `λ_p` on the primes `p` of the slopes with
  `∑_p λ_p v_p(1/a(C)) ≥ 1` for every simple cycle `C` in that component, where `a(C)` is the
  product of the slopes of `C`. For each component, two rational linear programs of which exactly
  one is feasible: one when the component satisfies (I), the other when it does not.
- `DigitWords.lean`: the two alternatives of Theorem B exclude each other, the bases divisible by 4,
  and the same growth for the words of last digits, for every even base (Proposition 11.6). That
  proposition applies `theoremA_a` to the graph with one loop per digit.
- `Examples.lean`, `ExampleDecimal.lean`: Examples 1.7–1.10 and Example 11.4 of the written proof.
- `Sanity.lean`: for every definition of the statements a test that holds and one that fails, and
  witnesses for the hypotheses of the theorems. The two published theorems `SUnitFiniteness` and
  `SchlickeweiSubspace` have no tests there; `Published.lean` proves them.
- `Verify.lean`: prints the axioms of the compared theorems and of the library.
- `BARRIERS.md`: the status of each theorem and of the two published theorems.
- `ArithmeticHeights/`, `DiophantineApproximation/`: code from github.com/rwst/Subspace-Theorems
  (see below).
- `sources/`: the statement, the written proof, the claims, the literature search, and the map from
  the written proof to the Lean proof.

## Code from Subspace-Theorems

`ArithmeticHeights/` and `DiophantineApproximation/` are 142 files copied from
[github.com/rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems) by Ralf Stephan, at
commit `e345643`, under the Apache License 2.0. Its licence is kept in `LICENSE-Subspace-Theorems`,
and every file keeps its copyright header. They are the import closure of the two theorems that
`Published.lean` uses: `NumberField.finite_setOf_sum_mem_eq_one` (the unit equation in a finitely
generated subgroup of `Kˣ`) and `NumberField.exists_finset_submodule_of_integer_of_affineProd_le`
(the Subspace Theorem for `S`-integral points). Four files were changed so that they build with
this package's Mathlib (v4.35.0); each says so under its header: `ArithmeticHeights/GramCovolume.lean`
and `ArithmeticHeights/SUnitTheorem.lean` (one import each), `ArithmeticHeights/PrekopaLeindler.lean`
(one theorem renamed) and `DiophantineApproximation/ModuleCovolume.lean` (one `simp` made explicit).
In 52 files, `ArithmeticHeights/SUnitTheorem.lean` and `ArithmeticHeights/PrekopaLeindler.lean` among
them, the headers record comment corrections. The two just named also received the build changes
listed above. All 142 headers identify the upstream commit. This copy omits the custom `positivity` extensions in
`ArithmeticHeights/Absolute.lean` and `ArithmeticHeights/Arakelov.lean` and keeps the height
lemmas they used.

## Prior Work and Antecedents

- Jan-Hendrik Evertse, Hans Peter Schlickewei, Wolfgang M. Schmidt, *[Linear equations in variables which lie in a multiplicative group](https://arxiv.org/abs/math/0409604)*, Annals of Mathematics 155 (2002), 807–836, Theorem 1.1. The finiteness of nondegenerate solutions. Its case for `S`-units of `ℚ` is the statement `SUnitFiniteness`, proved in `Published.lean`.
- Jan-Hendrik Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), 225–244. The finiteness theorem for nondegenerate `S`-unit equations.
- Alfred J. van der Poorten, Hans Peter Schlickewei, *The growth conditions for recurrence sequences*, Macquarie University Mathematics Report 82-0041 (1982). The same finiteness theorem. The authors describe the report in their revision [Additive relations in fields](https://doi.org/10.1017/S144678870003336X) (1991).
- Yuri F. Bilu, *[The many faces of the Subspace Theorem (after Adamczewski, Bugeaud, Corvaja, Zannier...)](https://arxiv.org/abs/0907.2098)*, Séminaire Bourbaki, Exposé 967, Astérisque 317 (2008), 1–38, Theorems 2.3 and 2.5. Schlickewei's `p`-adic Subspace Theorem, the statement `SchlickeweiSubspace`, proved in `Published.lean`.
- Hans Peter Schlickewei, *The p-adic Thue–Siegel–Roth–Schmidt theorem*, Archiv der Mathematik 29 (1977), 267–270. The `p`-adic Subspace Theorem.
- Enrico Bombieri, Walter Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006), Chapter 7. A proof of the Subspace Theorem with finitely many places.
- N. J. Fine, H. S. Wilf, *Uniqueness theorems for periodic functions*, Proceedings of the American Mathematical Society 16 (1965), 109–114. A word with periods `p` and `q` that is long enough has period `gcd(p, q)`. `PeriodOn.gcd` in `SyPeriods.lean` adapts Mathlib's form of this theorem (`List.HasPeriod.gcd`) to intervals of length at least `p + q`. This is Lemma 3.3(a), used in `periodOn_glue` for the gluing step of Lemma 5.5. The original text was not opened.
- P. Gordan, *[Ueber die Auflösung linearer Gleichungen mit reellen Coefficienten](https://zbmath.org/2717805)*, Mathematische Annalen 6 (1873), 23–28. Gordan's theorem of the alternative, proved here independently over `ℚ` as `wt_gordan` (`WtGordan.lean`) and `gordan_exclusive` (`WtCriterion.lean`). It gives the weights of Lemma 1.3 in `WtWeights.lean` and the rational point of Lemma 1.2. The scanned original was read at its statement and the start of its proof.
- L. Weaver, *[Finite descent and superlinear factor complexity in rational Collatz dynamics](https://rstation.ai/problems/collatz/papers/173)*, rStation Paper 173, version 1 (2026). The closest earlier result found: the shortcut Collatz map, one vertex with loops of slopes 1/2 and 3/2, at the logarithmic length for sufficiently large signed rational starts with the stated odd denominator bound.
- cassian_mahler, *[Rauzy Core Pruning, Explicit Low-Complexity Descent Horizons, and Subsequence-Free Local Forms for Rational Collatz Trajectories](https://rstation.ai/problems/collatz/papers/235)*, rStation Paper 235, version 1 (2026), Theorem 4.2(2). For shortcut trajectories this gives explicit descent by time Kn for at most AW factors at the enlarged length W and a restricted range of A. It also recalls the Fine-Wilf overlap lemma. The manuscript proves its overlap estimate directly.
- cassian_mahler, *[Subsequence-Free Quantitative Toric Subspace Reductions, Short-Anchor Excursion Determinants, and Zero-Clearing Fractional-Power Bounds for Collatz Trajectories](https://rstation.ai/problems/collatz/papers/236)*, rStation Paper 236, version 1 (2026), Theorems 3.2 and 4.1. Short-anchor excursions in the shortcut setting.
- cassian_mahler, *[Telescoped Multi-Block Subspace Exclusion, Direct Coset-Basis Elimination, and Rank-Two Core Trichotomy for Rational Collatz Trajectories](https://rstation.ai/problems/collatz/papers/240)*, rStation Paper 240, version 1 (2026), Theorem 3. Low-rank Rauzy cores for rational shortcut trajectories.
- cassian_mahler, *[Non-Unimodular Krylov Spectral-Projection Bridge Horizons and All-Order Cross-Order Rauzy Renormalization for Rational Collatz Trajectories](https://rstation.ai/problems/collatz/papers/243)*, rStation Paper 243, version 1 (2026), Theorems 1 and 2. Substitution schedules in the shortcut setting.
- Ralf Stephan, *[Superlinear complexity of the (3/2)^n steering word](https://arxiv.org/abs/2607.11648)*, Theorem 1.1. The rounding word of the powers of 3/2, an instance of Theorem A on one vertex with five loops of slope 3/2.
- Ralf Stephan, *[Transcendence criteria for the minimal word of the rational base 3/2](https://arxiv.org/abs/2609.19007)*, Theorem C and Theorem 5.9. The minimal word of ceiling iteration of 3x/2, with a rationality assumption on its growth constant.
- Ralf Stephan, *[The exponent 1/4 in three complexity bounds: integer bases, continued fractions, and the (3/2)^n steering word](https://arxiv.org/abs/2610.30937)*, Theorem 1.3. A sharper bound for the steering word along a subsequence of lengths.
- Artūras Dubickas, *[On integer sequences generated by linear maps](https://doi.org/10.1017/S0017089508004655)*, Glasgow Mathematical Journal 51 (2009), 243-252. Theorems 3 and 5: linear lower bounds for ceiling errors with a fixed rational multiplier and for parity words of positive integer 3x+1 orbits tending to infinity.
- Brandon Yates, *[Factor complexity of 3x + 1 itineraries of algebraic 2-adic integers](https://doi.org/10.5281/zenodo.25513182)*, Zenodo (2026). Bound for prefixes of itineraries of algebraic irrational 2-adic integers. Abstract only.
- Elias De Jesus, *[The 3x+1 Conjugacy Map Sends Every Sturmian Word to an Irrational 2-adic Integer](https://doi.org/10.5281/zenodo.22920055)*, Zenodo (2026). Corollary 9.3: the Dubickas lower bound for parity words of rational 2-adic starts when the words are not eventually periodic, ruling out Sturmian words.
- Elias De Jesus, *[Beyond Sturmian Words in the 3x+1 Periodicity Conjecture: A Periodic-Approximation and Arithmetic-Height Bridge](https://doi.org/10.5281/zenodo.23045140)*, Zenodo (2026). Theorem 17.2 and Corollary 17.3: an inequality between drift and complexity for rational starts of the 3x+1 map with parity word not eventually periodic.
- Elias De Jesus, *[A DRIFT-SENSITIVE COMPLEXITY BOUND FOR RATIONAL POINTS OF THE 3x + 1 CONJUGACY MAP](https://doi.org/10.5281/zenodo.23071769)*, Zenodo (2026). Theorem 9 and Corollaries 11 and 12: for rational starts whose parity words are not eventually periodic, a drift-dependent lower bound, superlinear at zero drift.
- Jingzhi Chen, *[Linear independence of short families of blocks in rational-power steering words](https://doi.org/10.5281/zenodo.25443749)*, Zenodo (2026). Independence of families of steering blocks with restrictions on starting positions. Abstract only.
- Shiwei Chen, *[Complexity of algebraic-base expansions, algebraic independence, and Mahler's 3/2 problem](https://doi.org/10.5281/zenodo.25392558)*, Zenodo (2026). Theorem 1 with its form (1), and Corollary 3.3. They imply the forward direction of Theorem A when each strongly connected component has all simple cycle slopes below one or all equal to positive integer powers of one non-integer rational above one.
- Ralf Stephan, *[The Evertse-Ferretti interval result for a set of weights, and the exponent 1/2 in three complexity bounds](https://arxiv.org/abs/2611.16536)*, arXiv (2026). Further estimates on the steering word. Abstract only.
- Jaan Allikvere, *[Periodic shadows, drift pressure, and transcendence of the 3x+1 conjugacy map](https://doi.org/10.5281/zenodo.21543841)*, Zenodo (2026). Corollaries 4.5, 5.7 and 5.11: for parity words that are not eventually periodic, superlinear complexity for rational starts at critical density and algebraic starts at or below critical uniform upper density, with an unconditional-in-density linear bound in Corollary 5.7.
- Justin Bondurant-David, *[Irrationality of the 3x+1 conjugacy map on codings of irrational rotations](https://doi.org/10.5281/zenodo.23604489)*, Zenodo (2026). Theorem 1.1: no rational start of the 3x+1 map codes an irrational rotation by an arc.
- Tyler B. Hughes, *[The Ouroboros Conjecture: Competing Attractors in Base 10 Among Last-Digit Collatz Maps](https://doi.org/10.5281/zenodo.24673248)*, Zenodo (2026), Lemma 14 and Section 6.1. The last-digit maps and the coding by a residue modulo b/2 and parities for b = 2m with m odd. The digit graph of `LastDigit.lean` comes from this coding, which the package proves again as Lemma 11.1 and uses in `theoremB` and `theoremB_decimal`.
- Tyler B. Hughes, *[Almost-Bounded Orbits in Natural Density for the Decimal Last-Digit Ouroboros Map (with a Lean 4 Formalization for Classical Collatz)](https://doi.org/10.5281/zenodo.25102049)*, Zenodo (2026). Natural density results for the decimal last-digit map.
- Tyler B. Hughes, *[Ouroboros and Collatz: One Rule, Bases 4 and 10, and the Structural Limits of Descent and Cycle Exclusion](https://doi.org/10.5281/zenodo.25275581)*, Zenodo (2026). Descent counts and cycles in bases four and ten.
- Bastián Espinoza, *[The structure of low complexity subshifts](https://arxiv.org/abs/2305.03096)*, Theorems 1, 2 and 4. Minimal subshifts of complexity that is not superlinear.
- Boris Adamczewski, Yann Bugeaud, *[On the complexity of algebraic numbers I. Expansions in integer bases](https://doi.org/10.4007/annals.2007.165.547)*, Annals of Mathematics 165 (2007), 547–565, Theorem 1. Superlinear complexity of the digits of irrational algebraic numbers, from the Subspace Theorem.
- Augustin-Louis Cauchy (1812) and Jacques Philippe Marie Binet (1812). The Cauchy–Binet identity, proved in `ArithmeticHeights/CauchyBinet.lean`. Cited in the copied files of Subspace-Theorems; not read.
- John William Scott Cassels, *An Introduction to the Geometry of Numbers*, Springer (1959), Chapters III, V and VIII. Lattices, successive minima and reduced bases in `ArithmeticHeights/` and `DiophantineApproximation/ReducedIntegralBasis.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Wolfgang M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785, Springer (1980), Chapter I, Lemma 8A. Used in `ArithmeticHeights/Nonarchimedean.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Thomas Struppeck, Jeffrey D. Vaaler, *Inequalities for heights of algebraic subspaces and the Thue–Siegel principle*, in *Analytic Number Theory* (Allerton Park, 1989), Birkhäuser (1990), 493–528. Used in `ArithmeticHeights/Nonarchimedean.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Paul Vojta, *Diophantine Approximations and Value Distribution Theory*, Lecture Notes in Mathematics 1239, Springer (1987). The Subspace Theorem for forms in general position, `DiophantineApproximation/SubspaceGeneralPosition.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Marc Hindry, Joseph H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in Mathematics 201, Springer (2000), Sections B.7 and D.4. Heights, Gauss's lemma and Siegel's lemma in `ArithmeticHeights/` and `DiophantineApproximation/AuxiliaryPolynomial.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Henri Cohen, *Advanced Topics in Computational Number Theory*, Springer (2000), §1.2. Pseudo-bases, `ArithmeticHeights/PseudoBasis.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Jan-Hendrik Evertse, Kálmán Győry, *Unit Equations in Diophantine Number Theory*, Cambridge University Press (2015), Chapters 4 and 6. The unit equation in `DiophantineApproximation/UnitEquation.lean` and `DiophantineApproximation/UnitEquationSeveral.lean`, from which `Published.lean` proves `SUnitFiniteness`. Cited in the copied files of Subspace-Theorems; not read.
- Ralf Stephan, *[Line counts and a census for the exceptions to ‖(3/2)^n‖ ≥ (3/4)^n, with an application to Waring's problem](https://doi.org/10.13140/RG.2.2.15019.20008)*, preprint (2026), doi:10.13140/RG.2.2.15019.20008, §7.3. Used in `DiophantineApproximation/SubspaceKeyInequality.lean`. Cited in the copied files of Subspace-Theorems; not read.
- Wolfgang M. Schmidt, *[On heights of algebraic subspaces and diophantine approximations](https://annals.math.princeton.edu/1967/85-3/p04)*, Annals of Mathematics 85 (1967), 430–472, Section 3, Theorem 1. Submodule.covolume_mixedLattice proves the covolume identity in the real and imaginary part embedding.
- Wolfgang M. Schmidt, *[Norm form equations](https://annals.math.princeton.edu/1972/96-3/p06)*, Annals of Mathematics 96 (1972), 526–551. NumberField.exists_finset_submodule_of_approxProd_le_extension extends the archimedean Subspace Theorem to several places.
- Wolfgang M. Schmidt, *[Simultaneous approximation to algebraic numbers by elements of a number field](https://doi.org/10.1007/BF01533775)*, Monatshefte für Mathematik 79 (1975), 55–66. Complex.exists_finset_submodule_of_prod_norm_le treats the Subspace Theorem step in simultaneous approximation.
- Wolfgang M. Schmidt, *[Simultaneous approximation to algebraic numbers by rationals](https://doi.org/10.1007/BF02392334)*, Acta Mathematica 125 (1970), 189–201. Complex.exists_finset_submodule_of_norm_sum_mul_prod_le and Complex.exists_finset_submodule_of_abs_mul_prod_norm_le give the Subspace Theorem step for its two systems of linear forms. Cited in the copied files of Subspace-Theorems; not read.
- Enrico Bombieri, Jeffrey D. Vaaler, *[On Siegel's lemma](https://doi.org/10.1007/BF01393823)*, Inventiones Mathematicae 73 (1983), 11–32, Theorem 8. NumberField.exists_basis_ker_prod_absMulHeight_le' gives the number-field basis bound at the Bombieri–Vaaler constant.
- Jeffrey D. Vaaler, *[The best constant in Siegel's lemma](https://doi.org/10.1007/s00605-003-0047-0)*, Monatshefte für Mathematik 140 (2003), 71–89, (1.4). ArithmeticHeights/BombieriVaalerMaxNorm.lean compares constants and the role of cube slicing.
- Damien Roy, Jeffrey Lin Thunder, *[A note on Siegel's lemma over number fields](https://doi.org/10.1007/BF01294863)*, Monatshefte für Mathematik 120 (1995), 307–318. ArithmeticHeights/BombieriVaalerMaxNorm.lean cites the need for discriminant dependence.
- Jeffrey D. Vaaler, *[A geometric inequality with applications to linear forms](https://msp.org/pjm/1979/83-2/pjm-v83-n2-p24-s.pdf)*, Pacific Journal of Mathematics 83 (1979), 543–553. two_pow_finrank_le_volume_inter_cube proves the cube section bound.
- András Prékopa, *[On logarithmic concave measures and functions](https://acta.bibl.u-szeged.hu/14411/)*, Acta Scientiarum Mathematicarum 34 (1973), Theorem 3. hasPrekopaLeindler_euclideanSpace gives the integral inequality used for log-concavity.
- Ernst Steinitz, *[Rechteckige Systeme und Moduln in algebraischen Zahlkörpern](https://doi.org/10.1007/BF01456849)*, Mathematische Annalen 71 (1911), 328–354 and 72 (1912), 297–345 (doi:10.1007/BF01456721). Submodule.exists_pseudoBasis gives the decomposition used in the number-field lattice construction.
- Jeffrey Lin Thunder, *[An adelic Minkowski-Hlawka theorem and an application to Siegel's lemma](https://doi.org/10.1515/crll.1996.475.167)*, Journal für die reine und angewandte Mathematik 475 (1996), 167–185. ArithmeticHeights/NumberFieldLattice.lean compares embeddings for the covolume identity.
- Jeffrey Lin Thunder, *[Siegel's lemma for function fields](https://doi.org/10.1307/mmj/1029005160)*, Michigan Mathematical Journal 42 (1995), 147–162. ArithmeticHeights/NumberFieldLattice.lean cites a different embedding convention.
- Yann Bugeaud, Kálmán Győry, *[Bounds for the solutions of unit equations](https://doi.org/10.4064/aa-74-1-67-80)*, Acta Arithmetica 74 (1996), 67–80. ArithmeticHeights/MinimaBasis.lean mentions an application of the basis bound to fundamental units.
- Jan-Hendrik Evertse, *[An improvement of the quantitative subspace theorem](https://www.numdam.org/item/CM_1996__101_3_225_0/)*, Compositio Mathematica 101 (1996), 225–311, Lemma 18. NumberField.finite_minimaGridSet uses rounding of the successive minima.
- Jan-Hendrik Evertse, Hans Peter Schlickewei, *[A quantitative version of the Absolute Subspace Theorem](https://doi.org/10.1515/crll.2002.060)*, Journal für die reine und angewandte Mathematik 548 (2002), 21–127, Section 9 and Lemmas 17.2 and 18.1. NumberField.exists_finset_submodule_forall_approxDomain_subset uses a parametric formulation. The proof in MinimaGrid.lean uses rounding at one place.
- Keith Conrad, *[Ostrowski for number fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskinumbfield.pdf)*, Expository notes on absolute values. AbsoluteValue.exists_heightOneSpectrum_rpow_eq treats nonarchimedean absolute values bounded by one on the ring of integers and strictly below one on some nonzero integer of the field.
- Boris Adamczewski, Yann Bugeaud, Florian Luca, *[Sur la complexité des nombres algébriques](https://doi.org/10.1016/j.crma.2004.04.012)*, Comptes Rendus Mathématique 339 (2004), 11–14. Real.exists_finset_submodule_of_repetition treats the three linear forms in the repetition argument.
- Klaus Friedrich Roth, *[Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300000644)*, Mathematika 2 (1955), 1–20. NumberField.finite_setOf_prod_min_one_le treats a number-field version of the approximation theorem.
- D. Ridout, *[The p-adic generalization of the Thue-Siegel-Roth theorem](https://doi.org/10.1112/S0025579300001339)*, Mathematika 5 (1958). NumberField.finite_setOf_prod_min_one_le allows approximation at several places over number fields.

## Verification

```sh
lake exe cache get
lake build CycleProductsFactorComplexityAffineWalks CycleProductsFactorComplexityAffineWalks.Sanity Solution
lake env lean CycleProductsFactorComplexityAffineWalks/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/cycle-products-factor-complexity-affine-walks

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
