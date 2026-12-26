# From `proof.md` to the Lean proof

The statements are those of `target.md`. This file maps the steps of the written proof `proof.md` to
the Lean theorems that prove or replace them, and lists where the Lean proof takes another route.
Unless a name is qualified, it lies in the namespace `CycleProductsFactorComplexityAffineWalks`. All files
are in `CycleProductsFactorComplexityAffineWalks/`.

The two results that the written proof uses without proof, Theorem SU and Theorem ST, are the
hypotheses `SUnitFiniteness` and `SchlickeweiSubspace` of `Defs.lean`. They enter only through
Section 9 (`no_system`). Lean proves the remaining results that the compared theorems need, in some
cases by a different argument.

## The table

In the rows for Section 1 the graph is finite, and `P` is a finite set of primes that contains every
prime divisor of the numerator or denominator of a slope. A component is given by a vertex `w` in it.

| `proof.md` | Lean theorem | File | How it is used |
|---|---|---|---|
| Lemma 1.1 (erasing cycles) | `SlopeGraph.exists_path_cycles`, `SlopeGraph.path_cycles_bounds`, `SlopeGraph.exists_cycles_of_closed` | `WtCriterion` | The full lemma. `exists_path_cycles` gives a simple path and simple cycles whose edges together are a permutation of the edges of `W`, so all pieces lie in a component that contains `W`. `path_cycles_bounds` gives the product, the lengths and the count of the cycles, with `H` the set of all vertices or the vertex set of a component. `exists_cycles_of_closed` is the closed case. The proof of linear growth uses only `SlopeGraph.wt_exists_cycle_split` (`WtCycles`): a walk longer than the number of vertices splits as `W₁ ++ C ++ W₂` with `C` a simple cycle and `W₁ ++ W₂` a walk. |
| (1.1) | `SlopeGraph.prod_int_iff` | `WtCriterion` | For the product of the slopes of a list of edges. |
| Theorem G (Gordan) | `wt_gordan`, `gordan_exclusive` | `WtGordan`, `WtCriterion` | Replaced by the theorem over `ℚ`: `wt_gordan` proves that one alternative holds, by induction on the rows, with sums over a `Finset` of rows, and `gordan_exclusive` that both cannot hold. |
| Lemma 1.2 (rational point) | `exists_rat_point` | `WtCriterion` | Derived from Gordan's theorem over `ℚ`. The proof of Lemma 1.3 does not need it, because the certificate of `wt_gordan` is already rational. |
| Lemma 1.3 (weights) | `SlopeGraph.condIOn_tfae`, `SlopeGraph.condI_iff_forall_weights` | `WtCriterion` | The equivalence of (i), (ii) and (iii) for the component of a vertex `w`, and the final sentence. The step (i) ⇒ (ii) is `SlopeGraph.wt_exists_pos_weights` (`WtWeights`), which gives positive rational weights, and `SlopeGraph.exists_int_weights`, which clears denominators. The proof of Theorem A(a) uses the form `SlopeGraph.wt_exists_weights` (`WtWeights`), with nonnegative rational weights. |
| Lemma 1.4 (linear growth) | `SlopeGraph.wt_linear_growth`, `SlopeGraph.exists_linear_growth` | `WtGrowth`, `Weights` | `exists_linear_growth` gives `c · |W| - C ≤ Σ λ_p v_p(a(W)⁻¹)` for walks in one component. The constants are `c = δ/(|V|+1)` and `C = δ + (|V|+1)K`, with `δ` the least weight of a simple cycle of the component if there is one, and `1` otherwise, and `K` the sum of the absolute values of the edge weights. |
| Lemma 1.5 | `SlopeGraph.not_int_of_closed`, `SlopeGraph.invSlope_ne_one` | `WtCriterion`, `SyBranches` | `not_int_of_closed` is the lemma. Section 6 uses `invSlope_ne_one`: for a nonempty `Z` in the component with `Z ++ Z` a walk, linear growth gives `M(Z) ≠ 1`. |
| Remark 1.6, weights with a potential | `SlopeGraph.condIOn_iff_hasPotential` | `WtCertificates` | The component of `w` satisfies (I) if and only if positive rational weights with a rational potential exist. With Lemma 1.3 this is the equivalence with the weights of (ii). The Lean proof uses `|V|` in place of `h_H`. |
| Remark 1.6, circulations | `SlopeGraph.not_condIOn_iff_exists_circulation`, `SlopeGraph.exists_cycles_of_circulation` | `WtCertificates` | The component fails (I) if and only if it has a nonzero circulation with values in `ℕ` and `∑_e f(e) d(e) ≤ 0`. Such circulations are sums of simple cycles. |
| Remark 1.6, the two linear programs | `SlopeGraph.potential_xor_circulation` | `WtCertificates` | Exactly one is feasible over `ℚ`: the weights with a potential, or the circulation with `∑_e f(e) = 1`. |
| Example 1.7 | `Sanity.not_condI_loopsExample`, `Examples.loops_val`, `Examples.states_altWalk`, `Examples.factorCount_altWalk` | `Sanity`, `Examples` | (I) fails; the valuation vectors, the states along the alternating walk of length `L`, and its two factors of each length `n` with `1 ≤ n < L`. Lean works with these finite prefixes of the infinite walk. |
| Example 1.8 | `Examples.twoLoops_val`, `Examples.twoLoops_no_single_prime`, `Examples.twoLoops_weights`, `Examples.condI_twoLoops`, `Examples.twoLoops_int`, `Examples.twoLoops_growth` | `Examples` | |
| Example 1.9 | `Examples.twoWay_reach`, `Examples.not_condI_twoWay`, `Examples.twoWay_closed` | `Examples` | |
| Example 1.10 | `Examples.oneWay_not_reach`, `Examples.condI_oneWay`, `Examples.oneWay_walk` | `Examples` | |
| Proposition 2.1 | `SlopeGraph.few_factors_nat`, `SlopeGraph.few_factors_of_not_condI` | `Converse` | The walk is a periodic word over one block (`periodicWord`). The states are natural numbers. `few_factors_of_not_condI` is Theorem A(b). |
| Lemma 3.1 | `height_mul_le`, `height_add_le`, `height_inv`, `abs_le_height`, `den_le_height`, `neg_le_padicValRat_of_den_le`, `abs_mul_prod_padicNorm_le_height` and the other lemmas of `Heights` | `Heights` | `height x = max(|num x|, den x)`. `abs_mul_prod_padicNorm_le_height` gives part (e) for sets of places that contain `∞`. |
| Lemma 3.2 | `exists_int_mul_den` | `Heights` | Replaced. The projective height is not introduced. Clearing denominators gives an integer vector whose coordinates are at most `∏ H(z_j)` in absolute value, and Corollary 3.4 is stated with this product. |
| Lemma 3.3(a) | `PeriodOn.gcd` | `SyPeriods` | From Mathlib's `List.HasPeriod.gcd` (Fine–Wilf), moved to intervals. |
| Lemma 3.3(b) | `periodOn_glue` | `SyPeriods` | Replaced. If `w` has period `p` on `[a, b)` and period `p' > 0` on `[a', b')`, with `a ≤ a'`, `b ≤ b' ≤ |w|` and an overlap of length at least `p + p'`, then `w` has the first period `p` on the union. |
| Theorem SU | hypothesis `SUnitFiniteness` | `Defs` | Used in `Ns.indep`. |
| Theorem ST | hypothesis `SchlickeweiSubspace` | `Defs` | Used in `subspace_sint`. |
| Corollary 3.4 | `subspace_sint` | `Heights` | For `S`-integer vectors, with the bound `(∏ H(z_j))^(-ε)`. |
| Lemma 4.1 | `SlopeGraph.abs_states_le` | `RdRuns` | `|x_t| ≤ g^t (|x_0| + t)` with one constant `g = rdGrowth` for the slopes and the translations. |
| Lemma 4.2 | `SlopeGraph.exists_compSeq` | `Reduction` | The output is the structure `CompSeq` of `Component.lean`, indexed by all `i : ℕ`. The walk is cut at the edges that leave a component (`exists_runs`), and a long piece is chosen along a subsequence (`exists_subseq_run`). |
| Lemma 5.1 | `FG.card_facs_le` | `SyFactors` | |
| Lemma 5.2(a) | `FG.sum_outdeg`, `FG.one_le_outdeg`, `FG.sig_add_card_le` | `SyFactors` | Lean uses the inequality `σ(k) + p_w(k) ≤ p_w(k+1) + 1` in place of the exact formula with `D_k`. |
| Lemma 5.2(b) | `FG.exists_order` | `SyFactors` | An order `k` with `n ≤ 2k`, at most `3A + 2` marked nodes and at most `6A + 3` marked transitions. |
| Lemma 5.3 (arcs) | `FG.node_succ_eq`, `FG.node_ne_of_unmarked`, `FG.arc_det` | `SyFactors` | `arc_det`: equal transitions give equal arcs. |
| Lemma 5.4 | `FG.exists_short_long` | `SyShapes` | Chosen at each scale separately. No subsequence is taken; the threshold `ℓ` comes from a pigeonhole over the scales `D^j`. |
| Lemma 5.5 (runs of short arcs) | `FG.run_rep`, `FG.run_noRep`, `FG.runEnd_le_of_noRep` | `SyRuns` | For the run from a marked position, stopped at the first long arc or at the final position. In the repetition case, with at most `β` marks and `2βℓ ≤ k`, Lean gives period `π` on `[ρ_{y₁}, ρ_q + π)`, a shorter interval than the written one. |
| Section 6.1 | `SlopeGraph.GlobalOK`, `SlopeGraph.ScaleOK`, `SlopeGraph.exists_globalOK` | `SyScale`, `SyFinal` | The standing hypotheses, as two structures. |
| Lemma 6.1 | `SlopeGraph.height_branchConst_le`, `SlopeGraph.height_invSlope_le`, `SlopeGraph.isSUnit_invSlope`, `SlopeGraph.isSInt_branchConst` | `SyBranches` | |
| Lemma 6.2(a) | `SlopeGraph.height_anchor_le` | `SyBranches` | |
| Lemma 6.2(b), (c) | `SlopeGraph.branch_anchor`, `SlopeGraph.branch_replicate_anchor`, `SlopeGraph.branch_rotate` | `SyBranches` | For `M(Z) ≠ 1`. In place of `Q(Z^c) = Q(Z)`, Lean proves that the branch of `Z^c` fixes `Q(Z)`. It proves the formula of (c). |
| Lemma 6.3 (periodic runs) | `SlopeGraph.ScaleOK.run_identity`, `SlopeGraph.ScaleOK.run_bound`, `SlopeGraph.ScaleOK.runEnd_bound` | `SyBoundary` | |
| Lemma 6.4 (boundary times) | `SlopeGraph.ScaleOK.gt_le_bnd`, `SlopeGraph.ScaleOK.gt_succ_sub`, `SlopeGraph.ScaleOK.mul_le_gt` | `SyBoundary` | At a scale with `GlobalOK`, `ScaleOK` and `B, B₁ ≥ 0`, the bound `t_j ≤ bnd … j · k` holds if all earlier boundary times lie before `T - k`. The gap `k < (t_{j+1} - t_j) D^{β'}` needs `t_j < T - k`. |
| Lemma 6.5(a) | `SlopeGraph.ScaleOK.group_identity`, `SlopeGraph.ScaleOK.S1_at` | `SyGroups`, `SyList` | |
| Lemma 6.5(b) | `SlopeGraph.ScaleOK.height_triple_Q`, `SlopeGraph.ScaleOK.height_triple_R`, `SlopeGraph.ScaleOK.tripAt_height` | `SyGroups`, `SyCoords` | |
| Lemma 6.5(c) | `FG.card_image_shape_le`, `FG.shape_det` | `SyShapes` | At most `(β' + 1)^(β + 1) β` shapes. |
| Lemma 7.1 | `SlopeGraph.ScaleOK.branchConst_take_le` | `SyGroups` | Replaced by a discrete Grönwall bound on the branch constants. |
| Lemma 7.2 (the gap) | `SlopeGraph.ScaleOK.size_R`, `SlopeGraph.ScaleOK.size_Qout`, `SlopeGraph.ScaleOK.S3_at` | `SyGroups`, `SyAssembly` | The gap is `η/2`. |
| Definition 8.1 | `System` | `SystemDef` | A structure with fields for (S1)–(S5); all indices `i : ℕ`. |
| Proposition 8.2 | `SlopeGraph.exists_system_of_compSeq`, `system_of_scales`, `SlopeGraph.exists_system` | `SyFinal`, `SyAssembly`, `SystemExists` | |
| Proposition 9.1 | `Ns.false_of_system`, `no_system` | `NsFinal`, `NoSystem` | |
| Section 9.1 (extraction) | `Ns.nsU`, `Ns.nsU_le_atTop` | `NsBasic` | One nonprincipal ultrafilter on `ℕ` replaces all extractions. "For all large `i` in the extraction" becomes "`∀ᶠ i in nsU`". |
| Lemma 9.2 | `Ns.height_mon`, `Ns.ρ_add`, `Ns.rate_mul`, `Ns.zsmul_mem_Kc` | `NsMono`, `NsRate` | The rate `ρ` is a limit along `nsU` (`Ns.exists_tendsto_of_bdd`). |
| Lemma 9.3 (independence) | `Ns.indep` | `NsMono` | Uses `SUnitFiniteness`. |
| Lemma 9.4 | `Ns.exists_reduced`, `Ns.evF_ne_zero`, `Ns.HB_evF` | `NsRate` | |
| Lemma 9.5 | `Ns.rate_reduced`, `Ns.rate_le` | `NsRate` | Uses both hypotheses, through `Ns.indep` and `subspace_sint`. |
| Lemma 9.6 (an order on `Γ`) | `Ns.exists_sep` | `NsLaurent` | Replaced: ties are broken by additive functionals that separate one point of a nonempty finite set of exponent vectors. No total order on `Γ` is built. |
| Lemma 9.7 (stable rank) | `Ns.Yv`, `Ns.span_Yv` | `NsBasis` | Not needed as a separate step: along an ultrafilter the rank is already stable. |
| Lemma 9.8 (adapted basis) | `Ns.exists_adapted`, `Ns.Adapted.indep` | `NsBasis` | `exists_adapted` uses both hypotheses. |
| Lemma 9.9 (leading class) | `Ns.Jf_rel`, `Ns.lead` | `NsLead` | `Jf_rel` is part (a). In place of part (b), for the selected column `b`, `lead` shows that the largest rate in `d_{0b}` is attained and that every rate in `J_{Nb} - d_{0b}` is at most that rate minus `η`, for every `N`. Several exponents can attain the largest rate; `Ns.exists_sep` breaks these ties later. |
| Section 9.6 (`C₁`, `N`, `p`) | `Ns.exists_Np` | `NsVal` | `N` and `p` are chosen along `nsU`. |
| Section 9.7 (the box and the forms) | `Ns.exists_laurent`, `Ns.box_count` | `NsVal`, `NsLaurent` | |
| Lemma 9.10 | `Ns.li_formP` | `NsForms` | |
| Lemma 9.11 (the product) | `Ns.forms_contra` | `NsFinal` | The estimate is made row by row, with `ε = 1/C₂`. |
| Section 10.1 | `SlopeGraph.condII_of_condI` | `Forward` | Theorem A(a): `exists_compSeq`, then `exists_system`, then `no_system`. |
| Lemma 11.1(a) | `lastDigitMap_eq`, `lastDigitMap_mod_half` | `LastDigit` | |
| Lemma 11.1(b) | `condI_of_digitSlope`, `digitGraph_condI` | `LastDigit` | `condI_of_digitSlope` is the argument for any graph with these slopes. The digit graph has vertices `Fin (b/2)` and one edge for each digit. |
| Lemma 11.1(c) | `isWalk_orbitWalk`, `states_orbitWalk`, `orbit_digits_eq`, `factorCount_orbitWalk_le` | `LastDigit` | In this order: the digit word is a walk, the orbit points are states along it, the determination of the digits, and the bound `p_W(n) ≤ (b/2) P(n)`. |
| Lemma 11.2 | `lastDigitMap_le` | `LastDigit` | `T_b(x) ≤ (b/2) x`. |
| Section 11.2, proof of Theorem B | `tendsto_of_condII`, `theoremB_of_condII` | `LastDigit` | `tendsto_of_condII` is the argument for even `b ≥ 2`, a positive start and any graph that satisfies (II), has the slopes of the digit edges, and in which every block of the digit word of the orbit is a walk with at most `M F(n)` factors of length `n` for every `n`, where `M ≥ 1` is a fixed integer and `F : ℕ → ℕ`. It concludes that the orbit is eventually periodic or `F(n)/n → ∞`. `theoremB_of_condII` is its case `b ≡ 2 (mod 4)` for the digit graph, with `M = b/2` and `F = P`: Theorem B from condition (II). `Main.lean` supplies (II) by Theorem A(a). |
| Section 11.2, last paragraph (the alternatives exclude each other) | `parityComplexity_le_of_repeat`, `not_tendsto_of_repeat` | `DigitWords` | If the orbit points at times `t < t'` agree, there are at most `t'` parity factors of each length. |
| Example 11.3 | `exists_iterate_two_eq_one` | `DigitWords` | Every orbit of `T_2` with a positive start reaches the fixed point `1`. |
| Example 11.4 | `Examples.decimal_edges`, `Examples.decimal_reach`, `Examples.decimal_simple_cycles`, `Examples.decimal_visits`, `Examples.decimal_anchor_one`, `Examples.decimal_parity_one`, `Examples.decimal_cycle_map`, `Examples.decimal_parity_five` | `ExampleDecimal` | The table, strong connectedness, the six simple cycles up to rotation, the visits to the vertices `0` and `1`, and the orbits of `1` and `5`. |
| Remark 11.5 | `lastDigitMap_odd_of_four_dvd`, `exists_parity_word_of_four_dvd`, `parityComplexity_le_of_four_dvd`, `not_tendsto_of_four_dvd`, `exists_mod_ne_of_four_dvd` | `DigitWords` | For `4 ∣ b`; the three theorems on orbits are for a positive start. |
| Proposition 11.6 | `digitComplexity_tendsto` | `DigitWords` | For even `b ≥ 2` and a positive start. It assumes `SUnitFiniteness` and `SchlickeweiSubspace`, through Theorem A(a). `digitComplexity b x₀ n` is `P_b(n)`. |
| Comparison after Proposition 11.6 | `parityComplexity_le_digitComplexity`, `digitComplexity_le_parityComplexity`, `tendsto_parity_iff_tendsto_digit` | `DigitWords` | `P(n) ≤ P_b(n)` for even `b ≥ 2`. For `b ≡ 2 (mod 4)`, `P_b(n) ≤ (b/2) P(n)`, and the two conclusions are equivalent. |

Remark 2.2 (on the order of the constants in Theorem A(b)), Section 10.2 (the order of the choices),
Remark 10.1 (no value of `K` or `n_0` is computed) and the finite checks of Section 12 are not
formalized.

## Other departures

- **Constants in Section 8.** The system has the gap `η/2` in place of `η`. The constant `c` of (S4)
  is `c_g / D^{β'}`, and `B_* = 2B`. The scales are reindexed by `i + i₀`.
- **Lemma 4.2.** Its constants are `K = n₀ = i + 2` and `B₁ = B + (m + 1)|V|(C + 1)`. The vertex `w`
  of the component is fixed by pigeonhole over the scales.
- **Theorem A(b).** The start is `x₀ = den(h)^K · Δ^ω · 2^n`, where the block has length `ω` and slope
  `q^n h` with `h` fixed. The constants are `A = σ + π` and `B = 1 + c(1 + σ + π)` with `c = den(h) Δ`.
- **Theorem B.** The digit graph has `b/2` vertices and `b` edges: the edge `c` goes from
  `c mod (b/2)` to `T_b(c) mod (b/2)`. For `b/2` odd the Chinese remainder theorem recovers
  `x mod b` from `x mod (b/2)` and `x mod 2`.
