/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.DigitWords
public import CycleProductsFactorComplexityAffineWalks.Walks
public import CycleProductsFactorComplexityAffineWalks.WtCycles
public import Mathlib.Data.List.Rotate
public import Mathlib.Tactic.NormNum

/-!
# The decimal graph (Example 11.4)

`G₁₀ = digitGraph 10` has the vertices `0, …, 4` and one edge for each digit `c = 0, …, 9`; the edge
`c` is the edge `e(c mod 5, c mod 2)` of the written proof.

* `decimal_edges`: the table of sources, targets and slopes.
* `decimal_reach`: the graph is strongly connected.
* `decimal_simple_cycles`: up to rotation it has six simple cycles.
* `decimal_visits`: among the four vertices of a walk of length `3`, one is `0` or `1`.
* `decimal_anchor_one`, `decimal_parity_one`, `decimal_cycle_map`, `decimal_parity_five`: the two
  periodic orbits named in the example, that of `1` and that of `5`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Examples

open SlopeGraph

/-- The residue graph `G₁₀` of Example 11.4. -/
abbrev decimalGraph : SlopeGraph (Fin 5) (Fin 10) := digitGraph 10 (by decide)

/-- Example 11.4: the source, the target and the slope of the edge of each digit `0, …, 9`. -/
theorem decimal_edges :
    (List.finRange 10).map (fun c => ((decimalGraph.src c).val, (decimalGraph.tgt c).val)) =
        [(0, 0), (1, 1), (2, 1), (3, 0), (4, 2), (0, 3), (1, 3), (2, 0), (3, 4), (4, 1)] ∧
      (List.finRange 10).map decimalGraph.slope =
        [1 / 2, 1 / 2, 1 / 2, 3 / 2, 1 / 2, 5 / 2, 1 / 2, 7 / 2, 1 / 2, 9 / 2] := by
  refine ⟨by decide, ?_⟩
  simp [List.finRange_succ, digitGraph, digitSlope]

/-- Example 11.4: `G₁₀` is strongly connected, by the closed walk `0 → 3 → 4 → 2 → 1 → 3 → 0`. -/
theorem decimal_reach (x y : Fin 5) : decimalGraph.Reach x y := by
  have st : ∀ c : Fin 10, decimalGraph.Reach (decimalGraph.src c) (decimalGraph.tgt c) := fun c =>
    Relation.ReflTransGen.single ⟨c, rfl, rfl⟩
  have h03 : decimalGraph.Reach 0 3 := st 5
  have h34 : decimalGraph.Reach 3 4 := st 8
  have h42 : decimalGraph.Reach 4 2 := st 4
  have h21 : decimalGraph.Reach 2 1 := st 2
  have h13 : decimalGraph.Reach 1 3 := st 6
  have h30 : decimalGraph.Reach 3 0 := st 3
  have hto : ∀ x : Fin 5, decimalGraph.Reach x 3 := by
    intro x
    fin_cases x
    · exact h03
    · exact h13
    · exact h21.trans h13
    · exact Relation.ReflTransGen.refl
    · exact (h42.trans h21).trans h13
  have hfrom : ∀ y : Fin 5, decimalGraph.Reach 3 y := by
    intro y
    fin_cases y
    · exact h30
    · exact (h34.trans h42).trans h21
    · exact h34.trans h42
    · exact Relation.ReflTransGen.refl
    · exact h34
  exact (hto x).trans (hfrom y)

/-- Example 11.4: a walk of length `3` visits the vertex `0` or the vertex `1`, at its start or after
one, two or three steps. -/
theorem decimal_visits : ∀ a b c : Fin 10, decimalGraph.IsWalk [a, b, c] →
    (decimalGraph.src a).val ∈ [0, 1] ∨ (decimalGraph.src b).val ∈ [0, 1] ∨
      (decimalGraph.src c).val ∈ [0, 1] ∨ (decimalGraph.tgt c).val ∈ [0, 1] := by
  have h : ∀ a b : Fin 10, decimalGraph.tgt a = decimalGraph.src b → ∀ c : Fin 10,
      decimalGraph.tgt b = decimalGraph.src c →
      (decimalGraph.src a).val ∈ [0, 1] ∨ (decimalGraph.src b).val ∈ [0, 1] ∨
        (decimalGraph.src c).val ∈ [0, 1] ∨ (decimalGraph.tgt c).val ∈ [0, 1] := by decide
  intro a b c hW
  have h1 := List.isChain_cons_cons.1 hW
  exact h a b h1.1 c (List.isChain_cons_cons.1 h1.2).1

/-- The six simple cycles of `G₁₀` in Example 11.4, as words of digits: the loops at `0` and `1`,
`0 → 3 → 0`, `1 → 3 → 4 → 1`, `1 → 3 → 4 → 2 → 1` and `0 → 3 → 4 → 2 → 0`. -/
def decimalCycles : List (List (Fin 10)) :=
  [[0], [1], [5, 3], [6, 8, 9], [6, 8, 4, 2], [5, 8, 4, 7]]

/-- Example 11.4: the six words are simple cycles, no two of them are rotations of each other, and
every simple cycle of `G₁₀` is a rotation of one of them. -/
theorem decimal_simple_cycles :
    (∀ C ∈ decimalCycles, decimalGraph.IsSimpleCycle C) ∧
      decimalCycles.Pairwise (fun C D => ¬ C ~r D) ∧
      ∀ C, decimalGraph.IsSimpleCycle C → ∃ D ∈ decimalCycles, C ~r D := by
  refine ⟨?_, by decide, ?_⟩
  · intro C hC
    simp only [decimalCycles, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by unfold IsWalk; decide, by decide, by decide⟩
  · intro C hC
    have hlen : C.length ≤ 5 := by simpa using hC.wt_length_le
    obtain ⟨hne, hW, hnd, hcl⟩ := hC
    have h1 : ∀ a : Fin 10, decimalGraph.tgt a = decimalGraph.src a →
        ∃ D ∈ decimalCycles, [a] ~r D := by decide
    have h2 : ∀ a b : Fin 10, decimalGraph.tgt a = decimalGraph.src b →
        decimalGraph.tgt b = decimalGraph.src a → ([a, b].map decimalGraph.src).Nodup →
        ∃ D ∈ decimalCycles, [a, b] ~r D := by decide
    have h3 : ∀ a b : Fin 10, decimalGraph.tgt a = decimalGraph.src b →
        ∀ c : Fin 10, decimalGraph.tgt b = decimalGraph.src c →
        decimalGraph.tgt c = decimalGraph.src a → ([a, b, c].map decimalGraph.src).Nodup →
        ∃ D ∈ decimalCycles, [a, b, c] ~r D := by decide
    have h4 : ∀ a b : Fin 10, decimalGraph.tgt a = decimalGraph.src b →
        ∀ c : Fin 10, decimalGraph.tgt b = decimalGraph.src c →
        ∀ d : Fin 10, decimalGraph.tgt c = decimalGraph.src d →
        decimalGraph.tgt d = decimalGraph.src a → ([a, b, c, d].map decimalGraph.src).Nodup →
        ∃ D ∈ decimalCycles, [a, b, c, d] ~r D := by decide
    have h5 : ∀ a b : Fin 10, decimalGraph.tgt a = decimalGraph.src b →
        ∀ c : Fin 10, decimalGraph.tgt b = decimalGraph.src c →
        ∀ d : Fin 10, decimalGraph.tgt c = decimalGraph.src d →
        ∀ e : Fin 10, decimalGraph.tgt d = decimalGraph.src e →
        decimalGraph.tgt e = decimalGraph.src a →
        ¬ ([a, b, c, d, e].map decimalGraph.src).Nodup := by decide
    unfold IsWalk at hW
    match C, hne, hlen, hW, hnd, hcl with
    | [a], _, _, _, _, hcl => exact h1 a (by simpa using hcl)
    | [a, b], _, _, hW, hnd, hcl =>
      simp only [List.isChain_cons_cons] at hW
      exact h2 a b hW.1 (by simpa using hcl) hnd
    | [a, b, c], _, _, hW, hnd, hcl =>
      simp only [List.isChain_cons_cons] at hW
      exact h3 a b hW.1 c hW.2.1 (by simpa using hcl) hnd
    | [a, b, c, d], _, _, hW, hnd, hcl =>
      simp only [List.isChain_cons_cons] at hW
      exact h4 a b hW.1 c hW.2.1 d hW.2.2.1 (by simpa using hcl) hnd
    | [a, b, c, d, e], _, _, hW, hnd, hcl =>
      simp only [List.isChain_cons_cons] at hW
      exact absurd hnd (h5 a b hW.1 c hW.2.1 d hW.2.2.1 e hW.2.2.2.1 (by simpa using hcl))

/-- Example 11.4: the edges of the digits of `5, 13, 20, 10` form a closed walk at the vertex `0`
with slope `15/16`; the composed map is `z ↦ (15/16) z + 5/16`, and `5` is its only fixed point. -/
theorem decimal_cycle_map :
    decimalGraph.WalkFrom 0 0 [5, 3, 0, 0] ∧
      (([5, 3, 0, 0] : List (Fin 10)).map decimalGraph.slope).prod = 15 / 16 ∧
      (∀ z : ℚ, ([5, 3, 0, 0] : List ℕ).foldl (fun y c => digitSlope c * y + digitTransl c) z =
        15 / 16 * z + 5 / 16) ∧
      ∀ z : ℚ, 15 / 16 * z + 5 / 16 = z ↔ z = 5 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, fun z => ?_, fun z => ?_⟩
  · simp [digitGraph, digitSlope]
    norm_num
  · simp [digitSlope, digitTransl]
    ring
  · constructor <;> intro h <;> linarith

/-- Example 11.4: the orbit of `1` is constant, and its parity word is `1^∞`. -/
theorem decimal_parity_one (t : ℕ) :
    (lastDigitMap 10)^[t] 1 = 1 ∧ (lastDigitMap 10)^[t] 1 % 2 = 1 := by
  have : (lastDigitMap 10)^[t] 1 = 1 := Function.iterate_fixed (by decide) t
  exact ⟨this, by rw [this]⟩

/-- Example 11.4: `1` is the only fixed point of the map `z ↦ z/2 + 1/2` of the loop at the
vertex `1`. -/
theorem decimal_anchor_one (z : ℚ) : digitSlope 1 * z + digitTransl 1 = z ↔ z = 1 := by
  norm_num [digitSlope, digitTransl]
  constructor <;> intro h <;> linarith

/-- Example 11.4: the orbit of `5` has period `4`, its parity word is `(1100)^∞`, and it has at most
`4` parity factors of each length. -/
theorem decimal_parity_five :
    (∀ t, (lastDigitMap 10)^[t] 5 = [5, 13, 20, 10].getD (t % 4) 0) ∧
      (∀ t, (lastDigitMap 10)^[t] 5 % 2 = [1, 1, 0, 0].getD (t % 4) 0) ∧
      ∀ n, parityComplexity 10 5 n ≤ 4 := by
  have h1 : ∀ t, (lastDigitMap 10)^[t] 5 = [5, 13, 20, 10].getD (t % 4) 0 := by
    intro t
    have hr : ∀ r < 4, lastDigitMap 10 ([5, 13, 20, 10].getD r 0) =
        [5, 13, 20, 10].getD ((r + 1) % 4) 0 := by decide
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, hr _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_mod]
  refine ⟨h1, fun t => ?_, fun n =>
    parityComplexity_le_of_repeat (t := 0) (by norm_num) (by rw [h1, h1]) n⟩
  have hr : ∀ r < 4, [5, 13, 20, 10].getD r 0 % 2 = [1, 1, 0, 0].getD r 0 := by decide
  rw [h1, hr _ (Nat.mod_lt _ (by norm_num))]

end Examples

end CycleProductsFactorComplexityAffineWalks
