/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Forward
public import CycleProductsFactorComplexityAffineWalks.LastDigit

/-!
# Further results on the last-digit maps (Sections 11.2 and 11.3)

Results of Section 11 of the written proof that stand beside Theorem B.

* The two alternatives of Theorem B exclude each other: if `T_b^[t] x₀ = T_b^[t'] x₀` with
  `t < t'`, then `P(n) ≤ t'` for every `n`, so `P(n)/n` does not tend to infinity
  (`parityComplexity_le_of_repeat`, `not_tendsto_of_repeat`).
* Example 11.3: every orbit of `T_2` with a positive start reaches `1`.
* Remark 11.5, for `4 ∣ b`: odd states are followed only by odd states, the parity word of a
  positive start is `0^j 1^∞`, and `P(n) ≤ n + 1`.
* Proposition 11.6, for every even `b ≥ 2` and given the two published theorems: if the orbit of a
  positive integer is not eventually periodic, the number `P_b(n)` of digit words of length `n`
  satisfies `P_b(n)/n → ∞`.
* For `b ≡ 2 (mod 4)`: `P(n) ≤ P_b(n) ≤ (b / 2) P(n)`, so `P(n)/n → ∞` exactly when
  `P_b(n)/n → ∞`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

open Finset Filter

/-- `digitComplexity b x₀ n = P_b(n)`: the number of distinct words `c_t c_{t+1} ⋯ c_{t+n-1}`
(`t ≥ 0`) in the digit word `c_t = x_t mod b` of the `T_b`-orbit `x_t = T_b^[t] x₀`. A word of
length `n` is a function `Fin n → ℕ`. For `b > 0` the letters are less than `b`, so the set of
these words is finite and `Set.ncard` counts it. -/
noncomputable def digitComplexity (b x₀ n : ℕ) : ℕ :=
  Set.ncard (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % b)

/-! ## The two alternatives of Theorem B exclude each other -/

/-- An orbit that repeats takes, from any time on, only the values at the first `t'` times. -/
theorem exists_lt_iterate_eq {f : ℕ → ℕ} {x₀ t t' : ℕ} (htt : t < t')
    (h : f^[t] x₀ = f^[t'] x₀) (s : ℕ) : ∃ r < t', f^[s] x₀ = f^[r] x₀ := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s < t'
    · exact ⟨s, hs, rfl⟩
    · obtain ⟨r, hr, he⟩ := ih (s - t' + t) (by omega)
      refine ⟨r, hr, ?_⟩
      rw [← he, show s = (s - t') + t' by omega, Function.iterate_add_apply, ← h,
        ← Function.iterate_add_apply]
      congr 2
      omega

/-- Section 11.2, last paragraph: the bound on the parity factors of an eventually periodic
orbit. -/
theorem parityComplexity_le_of_repeat {b x₀ t t' : ℕ} (htt : t < t')
    (h : (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) (n : ℕ) :
    parityComplexity b x₀ n ≤ t' := by
  unfold parityComplexity
  have hsub : (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2) ⊆
      ((range t').image fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2 :
        Finset (Fin n → ℕ)) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨r, hr, he⟩ := exists_lt_iterate_eq htt h s
    rw [coe_image]
    refine ⟨r, by simpa using hr, ?_⟩
    funext i
    simp only
    rw [Nat.add_comm r, Nat.add_comm s, Function.iterate_add_apply, ← he,
      ← Function.iterate_add_apply]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (card_range t').le

/-- A quotient `F(n)/n` with `F(n) ≤ C n + D` does not tend to infinity; used for the exclusivity in
Section 11.2 and for Remark 11.5. -/
theorem not_tendsto_div_of_le {F : ℕ → ℕ} {C D : ℕ} (h : ∀ n, F n ≤ C * n + D) :
    ¬ Tendsto (fun n : ℕ => (F n : ℝ) / (n : ℝ)) atTop atTop := by
  intro ht
  obtain ⟨n, h1, hn⟩ := ((ht.eventually_gt_atTop ((C : ℝ) + D)).and (eventually_ge_atTop 1)).exists
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by linarith)] at h1
  have h2 : (F n : ℝ) ≤ C * n + D := by exact_mod_cast h n
  nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- Section 11.2, last paragraph: the two alternatives of Theorem B exclude each other. -/
theorem not_tendsto_of_repeat {b x₀ : ℕ}
    (h : ∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) :
    ¬ Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  obtain ⟨t, t', htt, h⟩ := h
  exact not_tendsto_div_of_le (C := 0) (D := t') fun n => by
    simpa using parityComplexity_le_of_repeat htt h n

/-! ## Example 11.3: the base `2` -/

/-- Example 11.3: every orbit of `T_2` with a positive start reaches the fixed point `1`. -/
theorem exists_iterate_two_eq_one {x : ℕ} (hx : 0 < x) :
    lastDigitMap 2 1 = 1 ∧ ∃ t, (lastDigitMap 2)^[t] x = 1 := by
  refine ⟨by decide, ?_⟩
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h1 : x = 1
    · exact ⟨0, h1⟩
    · have hT : lastDigitMap 2 x = (x + 1) / 2 := by
        unfold lastDigitMap
        split_ifs with h
        · omega
        · rw [show x % 2 = 1 by omega, one_mul]
      obtain ⟨t, ht⟩ := ih (lastDigitMap 2 x) (by omega) (by omega)
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

/-! ## Remark 11.5: bases divisible by `4` -/

section FourDvd

variable {b : ℕ}

/-- Remark 11.5: for `4 ∣ b`, an odd state is followed by an odd state. -/
theorem lastDigitMap_odd_of_four_dvd (hb : 4 ∣ b) {x : ℕ} (hx : x % 2 = 1) :
    lastDigitMap b x % 2 = 1 := by
  have hc : x % b % 4 = x % 4 := Nat.mod_mod_of_dvd x hb
  have h4 : (x % b * x + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, hc]
    have : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases this with h | h <;> rw [h]
  unfold lastDigitMap
  rw [ite_eq_right (by omega)]
  omega

/-- Remark 11.5: for `4 ∣ b`, the parity word of a positive start is `0^j 1^∞`. -/
theorem exists_parity_word_of_four_dvd (hb : 4 ∣ b) {x₀ : ℕ} (hx : 0 < x₀) :
    ∃ j, ∀ t, (lastDigitMap b)^[t] x₀ % 2 = if t < j then 0 else 1 := by
  have hodd : ∀ x, x % 2 = 1 → ∀ t, (lastDigitMap b)^[t] x % 2 = 1 := by
    intro x hx t
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact lastDigitMap_odd_of_four_dvd hb ih
  induction x₀ using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x % 2 = 1
    · exact ⟨0, fun t => by simpa using hodd x h t⟩
    · have hT : lastDigitMap b x = x / 2 := by
        unfold lastDigitMap
        rw [ite_eq_left (by omega)]
      obtain ⟨j, hj⟩ := ih (x / 2) (by omega) (by omega)
      refine ⟨j + 1, fun t => ?_⟩
      cases t with
      | zero => simp; omega
      | succ t =>
        rw [Function.iterate_succ_apply, hT, hj t]
        simp

/-- Remark 11.5: the parity factors of length `n` are determined by the number of their zeros, which
is at most `n`. -/
theorem parityComplexity_le_of_four_dvd (hb : 4 ∣ b) {x₀ : ℕ} (hx : 0 < x₀) (n : ℕ) :
    parityComplexity b x₀ n ≤ n + 1 := by
  obtain ⟨j, hj⟩ := exists_parity_word_of_four_dvd hb hx
  unfold parityComplexity
  have hsub : (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2) ⊆
      ((range (n + 1)).image fun k : ℕ => fun i : Fin n => if i.val < k then 0 else 1 :
        Finset (Fin n → ℕ)) := by
    rintro _ ⟨t, rfl⟩
    rw [coe_image]
    refine ⟨min (j - t) n, by simp, ?_⟩
    funext i
    have := i.isLt
    simp only [hj]
    split_ifs <;> first | rfl | omega
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (card_range (n + 1)).le

/-- Remark 11.5: for `4 ∣ b` the second alternative of Theorem B never holds. -/
theorem not_tendsto_of_four_dvd (hb : 4 ∣ b) {x₀ : ℕ} (hx : 0 < x₀) :
    ¬ Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop :=
  not_tendsto_div_of_le (C := 1) (D := 1) fun n => by
    simpa using parityComplexity_le_of_four_dvd hb hx n

/-- Remark 11.5, the step of Lemma 11.1 that breaks: for `4 ∣ b` and any odd modulus `m`, the digit
`x mod b` is not determined by `x mod m` and the parity of `x`. -/
theorem exists_mod_ne_of_four_dvd (hb : 4 ∣ b) {m : ℕ} (hm : m % 2 = 1) :
    ∃ x x' : ℕ, 0 < x ∧ 0 < x' ∧ x % m = x' % m ∧ x % 2 = x' % 2 ∧ x % b ≠ x' % b := by
  refine ⟨1, 1 + m * 2, by omega, by omega, by rw [Nat.add_mul_mod_self_left], by omega, ?_⟩
  intro h
  have h4 := congrArg (· % 4) h
  simp only [Nat.mod_mod_of_dvd _ hb] at h4
  omega

end FourDvd

/-! ## Proposition 11.6: digit words for every even base -/

section Digits

variable {b : ℕ}

/-- The graph of the proof of Proposition 11.6: one vertex and one loop for every digit `c < b`,
with slope `digitSlope c`. -/
def digitLoops (b : ℕ) : SlopeGraph Unit (Fin b) where
  src _ := ()
  tgt _ := ()
  slope c := digitSlope c.val
  slope_pos c := digitSlope_pos c.val

/-- The digit words of an orbit form a finite set, so `digitComplexity` is its size. -/
theorem digitWords_finite (hb0 : 0 < b) (x₀ n : ℕ) :
    (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % b).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Iio b) fun _ => Set.finite_Iio b).subset ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, true_imp_iff]
  exact fun i => Nat.mod_lt _ hb0

/-- Proof of Proposition 11.6: a block of the digit word has at most `P_b(n)` factors of
length `n`. -/
theorem factorCount_orbitWalk_le_digitComplexity (hb0 : 0 < b) (x₀ y L n : ℕ) :
    factorCount (orbitWalk hb0 x₀ y L) n ≤ digitComplexity b x₀ n := by
  set W := orbitWalk hb0 x₀ y L with hW
  have hWlen : W.length = L := by simp [hW, orbitWalk]
  have hfin := digitWords_finite hb0 x₀ n
  set g : ℕ → (Fin n → ℕ) := fun i => fun j : Fin n => (lastDigitMap b)^[(y + i) + j.val] x₀ % b
    with hg
  calc factorCount W n = ((range (W.length + 1 - n)).image fun i => (W.drop i).take n).card := rfl
    _ ≤ ((range (W.length + 1 - n)).image g).card := by
        refine card_image_le_of_determined _ _ _ fun i hi i' hi' hgi => ?_
        rw [mem_range, hWlen] at hi hi'
        apply List.ext_getElem
        · simp [hWlen]; omega
        · intro j h1 h2
          have hjn : j < n := by simp at h1; omega
          have := congrFun hgi ⟨j, hjn⟩
          simp only [hg] at this
          simp only [List.getElem_take, List.getElem_drop, hW, orbitWalk, List.getElem_ofFn]
          ext
          simpa [Nat.add_assoc] using this
    _ ≤ hfin.toFinset.card := by
        apply card_le_card
        intro p hp
        obtain ⟨i, -, rfl⟩ := mem_image.1 hp
        rw [Set.Finite.mem_toFinset]
        exact ⟨y + i, rfl⟩
    _ = digitComplexity b x₀ n := by
        rw [digitComplexity, Set.ncard_eq_toFinset_card _ hfin]

/-- **Proposition 11.6**, given the two published theorems `SUnitFiniteness` and
`SchlickeweiSubspace`: for every even `b ≥ 2` and every positive integer `x₀` whose `T_b`-orbit is
not eventually periodic, the number `P_b(n)` of distinct digit words of length `n` satisfies
`P_b(n)/n → ∞`. -/
theorem digitComplexity_tendsto (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace)
    (hb : b % 2 = 0) (hb0 : 0 < b) {x₀ : ℕ} (hx : 0 < x₀)
    (hnp : ¬ ∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) :
    Tendsto (fun n : ℕ => (digitComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop :=
  (tendsto_of_condII hb hb0 hx (digitLoops b) (fun _ => rfl)
    (fun y L => List.isChain_iff_getElem.2 fun _ _ => rfl)
    ((digitLoops b).condII_of_condI hSU hST (condI_of_digitSlope _ fun _ => rfl)) _ one_pos
    fun y L n => by simpa using factorCount_orbitWalk_le_digitComplexity hb0 x₀ y L n).resolve_left
    hnp

/-- After Proposition 11.6: a digit determines its parity when `b` is even. -/
theorem parityComplexity_le_digitComplexity (hb : b % 2 = 0) (hb0 : 0 < b) (x₀ n : ℕ) :
    parityComplexity b x₀ n ≤ digitComplexity b x₀ n := by
  unfold parityComplexity digitComplexity
  have : (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2) =
      (fun w : Fin n → ℕ => fun i => w i % 2) ''
        (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % b) := by
    rw [← Set.range_comp]
    congr 1
    funext t i
    exact (Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hb)).symm
  rw [this]
  exact Set.ncard_image_le (digitWords_finite hb0 x₀ n)

/-- After Proposition 11.6: a digit word is determined by the residue of its first state modulo
`b / 2` and its parity word (Lemma 11.1). -/
theorem digitComplexity_le_parityComplexity (hb : b % 4 = 2) (x₀ n : ℕ) :
    digitComplexity b x₀ n ≤ b / 2 * parityComplexity b x₀ n := by
  classical
  have hD := digitWords_finite (show 0 < b by omega) x₀ n
  have hP := parityWords_finite (b := b) x₀ n
  -- one time for every digit word
  have hch : ∀ w ∈ hD.toFinset, ∃ t : ℕ,
      (fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % b) = w := fun w hw => by
    simpa using hw
  choose! τ hτ using hch
  rw [digitComplexity, parityComplexity, Set.ncard_eq_toFinset_card _ hD,
    Set.ncard_eq_toFinset_card _ hP, ← card_range (b / 2), ← card_product]
  refine card_le_card_of_injOn (fun w => ((lastDigitMap b)^[τ w] x₀ % (b / 2),
    fun i : Fin n => (lastDigitMap b)^[τ w + i.val] x₀ % 2)) ?_ ?_
  · intro w _
    refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩)
    rw [Set.Finite.mem_toFinset]
    exact ⟨τ w, rfl⟩
  · intro w hw w' hw' h
    simp only [Prod.mk.injEq] at h
    rw [← hτ w hw, ← hτ w' hw']
    funext i
    exact orbit_digits_eq hb x₀ _ _ n h.1 (fun j hj => congrFun h.2 ⟨j, hj⟩) i i.isLt

/-- After Proposition 11.6: for `b ≡ 2 (mod 4)` the conclusions of Theorem B and of
Proposition 11.6 are equivalent. -/
theorem tendsto_parity_iff_tendsto_digit (hb : b % 4 = 2) (x₀ : ℕ) :
    Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop ↔
      Tendsto (fun n : ℕ => (digitComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop := by
  have hm : (0 : ℝ) < ((b / 2 : ℕ) : ℝ) := by exact_mod_cast half_pos_of_mod_four hb
  constructor
  · refine fun h => tendsto_atTop_mono (fun n => ?_) h
    have : (parityComplexity b x₀ n : ℝ) ≤ digitComplexity b x₀ n := by
      exact_mod_cast parityComplexity_le_digitComplexity (by omega) (by omega) x₀ n
    gcongr
  · intro h
    refine tendsto_atTop_mono (fun n => ?_) (h.atTop_div_const hm)
    have : (digitComplexity b x₀ n : ℝ) ≤ ((b / 2 : ℕ) : ℝ) * parityComplexity b x₀ n := by
      exact_mod_cast digitComplexity_le_parityComplexity hb x₀ n
    rw [div_right_comm]
    gcongr
    rwa [div_le_iff₀' hm]

end Digits

end CycleProductsFactorComplexityAffineWalks
