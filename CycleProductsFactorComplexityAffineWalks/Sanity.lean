/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Main

/-!
# Sanity tests (`CycleProductsFactorComplexityAffineWalks.Sanity`)

Named theorems only, no `sorry`.

1. Small graphs: one loop of slope `1`, one loop of slope `1/2`, the graph of Example 1.7 of
   the written proof (two loops of slopes `3/2` and `2/3`), one edge between two vertices, and a
   graph with no edges.
2. For every definition, a test that holds and a test that fails, except the two parameterless
   propositions `SUnitFiniteness` and `SchlickeweiSubspace`, which state published theorems.
3. For every stated theorem, a witness for each of its hypotheses. The hypotheses
   `SUnitFiniteness` and `SchlickeweiSubspace` are published theorems and are left out.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Sanity

/-! ## Test graphs -/

/-- One vertex and one loop of slope `1`. Condition (I) fails for it. -/
def loopOne : SlopeGraph Unit Unit where
  src _ := ()
  tgt _ := ()
  slope _ := 1
  slope_pos _ := one_pos

/-- One vertex and one loop of slope `1/2` (the even branch of every `T_b`). Condition (I)
holds for it. -/
def loopHalf : SlopeGraph Unit Unit where
  src _ := ()
  tgt _ := ()
  slope _ := 1 / 2
  slope_pos _ := by norm_num

/-- Example 1.7 of the written proof: one vertex, a loop `false` of slope `3/2` and a loop
`true` of slope `2/3`. Condition (I) fails for it. -/
def loopsExample : SlopeGraph Unit Bool where
  src _ := ()
  tgt _ := ()
  slope e := if e then 2 / 3 else 3 / 2
  slope_pos e := by cases e <;> norm_num

/-- Two vertices `false`, `true` and one edge from `false` to `true` of slope `1`. -/
def arrow : SlopeGraph Bool Unit where
  src _ := false
  tgt _ := true
  slope _ := 1
  slope_pos _ := one_pos

/-- One vertex and no edges. -/
def edgeless : SlopeGraph Unit Empty where
  src e := e.elim
  tgt e := e.elim
  slope e := e.elim
  slope_pos e := e.elim

/-! ## Walks, simple cycles, reachability and states -/

theorem isWalk_loopOne : SlopeGraph.IsWalk loopOne [(), (), ()] :=
  List.isChain_replicate_of_rel 3 rfl

theorem not_isWalk_arrow : ¬ SlopeGraph.IsWalk arrow [(), ()] := by
  intro h
  have h' := List.isChain_pair.1 h
  simp [arrow] at h'

theorem isWalk_arrow_single : SlopeGraph.IsWalk arrow [()] :=
  List.isChain_singleton _

theorem isSimpleCycle_loopOne : SlopeGraph.IsSimpleCycle loopOne [()] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton _, List.nodup_singleton _, rfl⟩

theorem not_isSimpleCycle_loopOne_twice : ¬ SlopeGraph.IsSimpleCycle loopOne [(), ()] := by
  intro h
  have h' := h.2.2.1
  simp [loopOne] at h'

theorem not_isSimpleCycle_arrow : ¬ SlopeGraph.IsSimpleCycle arrow [()] := by
  intro h
  have h' := h.2.2.2
  simp [arrow] at h'

theorem reach_arrow : SlopeGraph.Reach arrow false true :=
  Relation.ReflTransGen.single ⟨(), rfl, rfl⟩

theorem not_reach_arrow : ¬ SlopeGraph.Reach arrow true false := by
  intro h
  have key : ∀ y, Relation.ReflTransGen
      (fun a c => ∃ e, arrow.src e = a ∧ arrow.tgt e = c) true y → y = true := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨e, he₁, -⟩ := hbc
      subst ih
      simp [arrow] at he₁
  exact absurd (key false h) (by decide)

/-- The fixed point `1` of `z ↦ z / 2 + 1 / 2`, the odd branch of `T_2`. -/
theorem states_loopHalf :
    SlopeGraph.States loopHalf (fun _ => 1 / 2) [(), ()] (fun _ => 1) := by
  intro i h
  simp [loopHalf]
  norm_num

theorem not_states_loopOne :
    ¬ SlopeGraph.States loopOne (fun _ => 0) [()] (fun i => (i : ℚ)) := by
  intro h
  have h' := h 0 (by simp)
  simp [loopOne] at h'

/-! ## Condition (I) -/

/-- The slope product of any word over the loop of slope `1/2`. -/
theorem loopHalf_prod (C : List Unit) :
    (C.map (SlopeGraph.slope loopHalf)).prod = (1 / 2 : ℚ) ^ C.length := by
  induction C with
  | nil => simp
  | cons a C _ => simp [List.map_cons, List.prod_cons, pow_succ, loopHalf, mul_comm]

theorem condI_loopHalf : SlopeGraph.CondI loopHalf := by
  rintro ⟨w, S, hS, hC, z, hz⟩
  have hprod : ∀ T : Multiset (List Unit),
      (T.map fun C => (C.map (SlopeGraph.slope loopHalf)).prod).prod =
        (1 / 2 : ℚ) ^ (T.map List.length).sum := by
    intro T
    induction T using Multiset.induction_on with
    | empty => simp
    | cons C T ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, loopHalf_prod, Multiset.map_cons,
        Multiset.sum_cons, pow_add]
  rw [hprod] at hz
  obtain ⟨C, hCS⟩ := Multiset.exists_mem_of_ne_zero hS
  have hCne : C ≠ [] := (hC C hCS).1.1
  have hlen : 1 ≤ C.length := List.length_pos_iff.2 hCne
  have hle : C.length ≤ (S.map List.length).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hCS)
  set k := (S.map List.length).sum
  have hk : 1 ≤ k := le_trans hlen hle
  have hpos : (0 : ℚ) < (1 / 2) ^ k := by positivity
  have hlt : (1 / 2 : ℚ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  rw [hz] at hpos hlt
  have h0 : (0 : ℤ) < z := by exact_mod_cast hpos
  have h1 : z < 1 := by exact_mod_cast hlt
  omega

theorem not_condI_loopOne : ¬ SlopeGraph.CondI loopOne := by
  refine fun h => h ⟨(), {[()]}, by simp, ?_, 1, by simp [loopOne]⟩
  intro C hC
  rw [Multiset.mem_singleton] at hC
  subst hC
  exact ⟨isSimpleCycle_loopOne, fun _ _ => ⟨Relation.ReflTransGen.refl,
    Relation.ReflTransGen.refl⟩⟩

/-- Example 1.7: the loops of slopes `3/2` and `2/3` have slope product `1`. -/
theorem not_condI_loopsExample : ¬ SlopeGraph.CondI loopsExample := by
  refine fun h => h ⟨(), [false] ::ₘ {[true]}, by simp, ?_, 1, ?_⟩
  · intro C hC
    have hsc : ∀ e : Bool, SlopeGraph.IsSimpleCycle loopsExample [e] := fun e =>
      ⟨List.cons_ne_nil _ _, List.isChain_singleton _, List.nodup_singleton _, rfl⟩
    rw [Multiset.mem_cons, Multiset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      exact ⟨hsc _, fun _ _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
  · simp [loopsExample]

/-! ## Factor counts -/

theorem factorCount_alternating : factorCount [true, false, true, false] 2 = 2 := by
  decide

theorem factorCount_alternating_ne : factorCount [true, false, true, false] 2 ≠ 3 := by
  decide

theorem factorCount_mixed : factorCount [true, false, false, true] 2 = 3 := by
  decide

/-- A constant word has at most one factor of each length. -/
theorem factorCount_replicate_le (m n : ℕ) : factorCount (List.replicate m ()) n ≤ 1 := by
  unfold factorCount
  apply Finset.card_le_one.2
  intro a ha c hc
  simp only [Finset.mem_image, Finset.mem_range, List.length_replicate] at ha hc
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hc
  simp only [List.drop_replicate, List.take_replicate]
  congr 1
  omega

/-! ## Condition (II) -/

theorem condIIAt_edgeless : SlopeGraph.CondIIAt edgeless (fun e => e.elim) 1 1 1 := by
  refine ⟨2, 1, le_rfl, le_rfl, ?_⟩
  intro n hn W x hW _ _ _ _
  exfalso
  cases W with
  | nil => simp at hW; omega
  | cons e _ => exact e.elim

theorem condII_edgeless : SlopeGraph.CondII edgeless := by
  intro b A B η _ _ _ _
  refine ⟨2, 1, le_rfl, le_rfl, ?_⟩
  intro n hn W x hW _ _ _ _
  exfalso
  cases W with
  | nil => simp at hW; omega
  | cons e _ => exact e.elim

theorem not_condIIAt_loopOne : ¬ SlopeGraph.CondIIAt loopOne (fun _ => 0) 1 1 1 := by
  rintro ⟨K, n₀, hK, hn₀, h⟩
  have hpow : (2 : ℝ) ^ ((1 : ℝ) * (n₀ : ℝ)) = (2 : ℝ) ^ n₀ := by
    rw [one_mul, Real.rpow_natCast]
  have hcast : (((2 : ℚ) ^ n₀ : ℚ) : ℝ) = (2 : ℝ) ^ n₀ := by push_cast; rfl
  have hge : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
  have key := h n₀ le_rfl (List.replicate (K * n₀) ()) (fun _ => (2 : ℚ) ^ n₀)
    (by simp) (List.isChain_replicate_of_rel _ rfl)
    (fun i hi => by simp [loopOne])
    (by rw [hpow, hcast, abs_of_pos (by positivity)])
    (fun i _ => by
      refine ⟨by rw [hpow, hcast, abs_of_pos (by positivity)], ?_⟩
      rw [hpow]
      have hden : ((2 : ℚ) ^ n₀).den = 1 := by
        rw [Rat.den_pow]
        simp
      rw [hden]
      exact_mod_cast hge)
  have hle : (factorCount (List.replicate (K * n₀) ()) n₀ : ℝ) ≤ 1 := by
    exact_mod_cast factorCount_replicate_le _ _
  have hn : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  linarith

theorem not_condII_loopOne : ¬ SlopeGraph.CondII loopOne := fun h =>
  not_condIIAt_loopOne (h _ 1 1 1 one_pos le_rfl one_pos le_rfl)

/-! ## The last-digit map and parity complexity -/

/-- The cycle `5 → 13 → 20 → 10 → 5` of `T_10` (Example 11.4 of the written proof). -/
theorem lastDigitMap_cycle :
    lastDigitMap 10 5 = 13 ∧ lastDigitMap 10 13 = 20 ∧ lastDigitMap 10 20 = 10 ∧
      lastDigitMap 10 10 = 5 := by
  decide

theorem lastDigitMap_ne : lastDigitMap 10 5 ≠ 12 := by
  decide

/-- `1` is a fixed point of `T_10`. -/
theorem iterate_lastDigitMap_one (k : ℕ) : (lastDigitMap 10)^[k] 1 = 1 :=
  Function.iterate_fixed (by decide) k

theorem parityComplexity_one (n : ℕ) : parityComplexity 10 1 n = 1 := by
  unfold parityComplexity
  simp [iterate_lastDigitMap_one, Set.range_const]

theorem parityComplexity_one_ne : parityComplexity 10 1 1 ≠ 2 := by
  rw [parityComplexity_one]
  decide

/-- The orbit `2, 1, 1, …` of `T_10` has parity word `0 1 1 1 ⋯`, with two words of length `1`. -/
theorem parityComplexity_two : parityComplexity 10 2 1 = 2 := by
  unfold parityComplexity
  have hrange : (Set.range fun t : ℕ => fun i : Fin 1 => (lastDigitMap 10)^[t + i.val] 2 % 2) =
      {fun _ => 0, fun _ => 1} := by
    ext w
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      cases t with
      | zero =>
        left
        funext i
        simp
      | succ t =>
        right
        funext i
        have h2 : lastDigitMap 10 2 = 1 := by decide
        simp [Function.iterate_succ_apply, h2, iterate_lastDigitMap_one]
    · rintro (rfl | rfl)
      · exact ⟨0, by funext i; simp⟩
      · refine ⟨1, ?_⟩
        funext i
        have h2 : lastDigitMap 10 2 = 1 := by decide
        simp [h2]
  rw [hrange, Set.ncard_pair]
  intro h
  have := congrFun h 0
  simp at this

/-! ## Witnesses for the hypotheses of the stated theorems -/

/-- The hypotheses `SUnitFiniteness` and `SchlickeweiSubspace` are published theorems and are
left out here. -/
theorem theoremA_nonvacuous :
    ∃ (V : Type) (E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (_ : SlopeGraph V E), True :=
  ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, loopOne, trivial⟩

/-- The hypotheses `SUnitFiniteness` and `SchlickeweiSubspace` are published theorems and are
left out here. The graph `loopHalf` satisfies condition (I). -/
theorem theoremA_a_nonvacuous :
    ∃ (V : Type) (E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : SlopeGraph V E) (_ : SlopeGraph.CondI G) (_ : E → ℚ) (A B η : ℝ)
      (_ : 0 < A) (_ : 1 ≤ B) (_ : 0 < η) (_ : η ≤ 1), True :=
  ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, loopHalf, condI_loopHalf,
    fun _ => 0, 1, 1, 1, one_pos, le_rfl, one_pos, le_rfl, trivial⟩

/-- The graph `loopsExample` of Example 1.7 does not satisfy condition (I). -/
theorem theoremA_b_nonvacuous :
    ∃ (V : Type) (E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : SlopeGraph V E) (_ : ¬ SlopeGraph.CondI G), True :=
  ⟨Unit, Bool, inferInstance, inferInstance, inferInstance, loopsExample,
    not_condI_loopsExample, trivial⟩

/-- The hypotheses `SUnitFiniteness` and `SchlickeweiSubspace` are published theorems and are
left out here. -/
theorem theoremB_nonvacuous :
    ∃ (b x₀ : ℕ) (_ : b % 4 = 2) (_ : 0 < x₀), True :=
  ⟨10, 1, by decide, Nat.one_pos, trivial⟩

/-- The hypotheses `SUnitFiniteness` and `SchlickeweiSubspace` are published theorems and are
left out here. -/
theorem theoremB_decimal_nonvacuous : ∃ (x₀ : ℕ) (_ : 0 < x₀), True :=
  ⟨1, Nat.one_pos, trivial⟩

end Sanity

end CycleProductsFactorComplexityAffineWalks
