/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyFactors
public import CycleProductsFactorComplexityAffineWalks.SyPeriods

/-!
# Runs of short arcs (Lemmas 5.4 and 5.5)

Fix a word `w`, an order `k` and a length `ℓ`. The arc at a marked position `r < T - k` is
*short* if `nxt r - r ≤ ℓ`. The run from a marked position `ρ_0` is the sequence
`ρ_y = nxt^y(ρ_0)`, stopped at the first index `q` (`runLen`) with `ρ_q = T - k` or with a
long arc at `ρ_q`; `runEnd = ρ_q`. For `k ≤ T`, Lemma 5.5 is `run_noRep` (case (1): the marks
`μ_y = v(ρ_y)` are distinct) and `run_rep` (case (2), with at most `β` marks and `2βℓ ≤ k`: for
the first repetition `y₁ < y₂`, `w` has period `π = ρ_{y₂} - ρ_{y₁}` on `[ρ_{y₁}, ρ_q + π)`).

Departures from the written proof.

* Lemma 5.4 passes to a subsequence along which the arc lengths divided by `k` converge. Here
  the threshold between short and long arcs is chosen at each scale by pigeonhole
  (`exists_short_long`): the at most `β'` arc lengths avoid one of the `β' + 1` windows
  `(k / D^{s+1}, k / D^s]`, so every arc has length `≤ ℓ = ⌊k / D^{s+1}⌋` or
  `> k / D^{β'}`. Hence `D ℓ ≤ k` and long arcs have length at least `k / D^{β'}`; the ratio
  `ℓ / k` is only bounded by `1 / D`, which is enough once `D` is large (Section 6.4).
* The number of marks is only bounded by `β` (no passage to a subsequence making it constant).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe v

open Finset

namespace FG

variable {E : Type v} [DecidableEq E]

/-- The run from `ρ_0`: `ρ_y = nxt^y(ρ_0)`. -/
def rho (w : List E) (k ρ0 y : ℕ) : ℕ := (nxt w k)^[y] ρ0

/-- The arc at `r` is short: `nxt r - r ≤ ℓ`. -/
def IsShort (w : List E) (k ℓ r : ℕ) : Prop := nxt w k r - r ≤ ℓ

/-- Shortness is decidable. -/
instance decIsShort (w : List E) (k ℓ : ℕ) : DecidablePred (IsShort w k ℓ) :=
  fun r => inferInstanceAs (Decidable (nxt w k r - r ≤ ℓ))

variable {w : List E} {k ℓ : ℕ}

/-- The recursion of the run. -/
theorem rho_succ (ρ0 y : ℕ) : rho w k ρ0 (y + 1) = nxt w k (rho w k ρ0 y) :=
  Function.iterate_succ_apply' _ _ _

/-- The run starts at `ρ_0`. -/
@[simp] theorem rho_zero (ρ0 : ℕ) : rho w k ρ0 0 = ρ0 := rfl

/-- The run never moves backwards. -/
theorem rho_mono (ρ0 : ℕ) {y y' : ℕ} (h : y ≤ y') : rho w k ρ0 y ≤ rho w k ρ0 y' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [rho_succ]; exact le_trans ih (le_nxt _)

/-- The run moves at least one step at a time until it reaches `T - k`. -/
theorem min_le_rho (ρ0 y : ℕ) : min (ρ0 + y) (w.length - k) ≤ rho w k ρ0 y := by
  induction y with
  | zero => simp only [rho_zero]; omega
  | succ y ih =>
    rw [rho_succ]
    by_cases h : rho w k ρ0 y < w.length - k
    · have := (nxt_spec h).1; omega
    · rw [nxt_of_le (not_lt.1 h)]; omega

/-- The run stays inside the positions. -/
theorem rho_le {ρ0 : ℕ} (h : ρ0 ≤ w.length - k) (y : ℕ) : rho w k ρ0 y ≤ w.length - k := by
  induction y with
  | zero => exact h
  | succ y ih => rw [rho_succ]; exact nxt_le ih

/-- Every point of a run from a marked position is marked. -/
theorem rho_marked {ρ0 : ℕ} (h : IsMarked w k ρ0) (y : ℕ) : IsMarked w k (rho w k ρ0 y) := by
  induction y with
  | zero => exact h
  | succ y ih =>
    rw [rho_succ]
    by_cases hy : rho w k ρ0 y < w.length - k
    · exact (nxt_spec hy).2.1
    · rwa [nxt_of_le (not_lt.1 hy)]

/-- The run reaches `T - k` or a long arc. -/
theorem exists_stop (w : List E) (k ℓ ρ0 : ℕ) :
    ∃ y, w.length - k ≤ rho w k ρ0 y ∨ ¬ IsShort w k ℓ (rho w k ρ0 y) :=
  ⟨w.length - k, Or.inl (by have := min_le_rho (w := w) (k := k) ρ0 (w.length - k); omega)⟩

/-- The number `q` of short arcs in the run from `ρ_0`. -/
def runLen (w : List E) (k ℓ ρ0 : ℕ) : ℕ := Nat.find (exists_stop w k ℓ ρ0)

/-- The end `ρ_q` of the run from `ρ_0`. -/
def runEnd (w : List E) (k ℓ ρ0 : ℕ) : ℕ := rho w k ρ0 (runLen w k ℓ ρ0)

/-- Case (2) of Lemma 5.5: two of the marks `μ_0, …, μ_q` of the run coincide. -/
abbrev Rep (w : List E) (k ℓ ρ0 : ℕ) : Prop :=
  ∃ y, y ≤ runLen w k ℓ ρ0 ∧ ∃ y', y' < y ∧ node w k (rho w k ρ0 y') = node w k (rho w k ρ0 y)

/-- In case (2), the least index `y₂` whose mark repeats an earlier one (`0` otherwise). -/
def runY2 (w : List E) (k ℓ ρ0 : ℕ) : ℕ :=
  if h : Rep w k ℓ ρ0 then Nat.find h else 0

/-- In case (2), the least index `y₁ < y₂` with `μ_{y₁} = μ_{y₂}` (`0` otherwise). -/
def runY1 (w : List E) (k ℓ ρ0 : ℕ) : ℕ :=
  if h : Rep w k ℓ ρ0 then Nat.find (Nat.find_spec h).2 else 0

/-- The period `π = ρ_{y₂} - ρ_{y₁}` of case (2). -/
def runPer (w : List E) (k ℓ ρ0 : ℕ) : ℕ :=
  rho w k ρ0 (runY2 w k ℓ ρ0) - rho w k ρ0 (runY1 w k ℓ ρ0)

/-- The start `t = ρ_{y₁}` of the periodic part in case (2). -/
def runStart (w : List E) (k ℓ ρ0 : ℕ) : ℕ := rho w k ρ0 (runY1 w k ℓ ρ0)

/-- The number `c` of Lemma 6.5(c): `y₂` in case (2), `q` in case (1). -/
def runC (w : List E) (k ℓ ρ0 : ℕ) : ℕ :=
  if Rep w k ℓ ρ0 then runY2 w k ℓ ρ0 else runLen w k ℓ ρ0

/-- Before the end of the run, the arcs are short and start before `T - k`. -/
theorem rho_lt_of_lt_runLen {ρ0 y : ℕ} (hy : y < runLen w k ℓ ρ0) :
    rho w k ρ0 y < w.length - k ∧ IsShort w k ℓ (rho w k ρ0 y) := by
  have := Nat.find_min (exists_stop w k ℓ ρ0) hy
  push Not at this
  exact this

/-- The end of the run is `T - k` or carries a long arc. -/
theorem runEnd_spec (ρ0 : ℕ) :
    w.length - k ≤ runEnd w k ℓ ρ0 ∨ ¬ IsShort w k ℓ (runEnd w k ℓ ρ0) :=
  Nat.find_spec (exists_stop w k ℓ ρ0)

/-- Inside the run the points strictly increase. -/
theorem rho_lt_succ {ρ0 y : ℕ} (hy : y < runLen w k ℓ ρ0) :
    rho w k ρ0 y < rho w k ρ0 (y + 1) := by
  rw [rho_succ]
  exact (nxt_spec (rho_lt_of_lt_runLen hy).1).1

/-- Inside the run the points strictly increase. -/
theorem rho_strictMono {ρ0 y y' : ℕ} (h : y < y') (hy' : y' ≤ runLen w k ℓ ρ0) :
    rho w k ρ0 y < rho w k ρ0 y' := by
  induction h with
  | refl => exact rho_lt_succ (ℓ := ℓ) (by omega)
  | step h ih => exact lt_trans (ih (by omega)) (rho_lt_succ (ℓ := ℓ) (by omega))

/-- Consecutive points of the run differ by at most `ℓ`, so `ρ_{y'} - ρ_y ≤ (y' - y) ℓ`. -/
theorem rho_sub_le {ρ0 y y' : ℕ} (h : y ≤ y') (hy' : y' ≤ runLen w k ℓ ρ0) :
    rho w k ρ0 y' ≤ rho w k ρ0 y + (y' - y) * ℓ := by
  induction y', h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := ih (by omega)
    have h2 := (rho_lt_of_lt_runLen (w := w) (k := k) (ℓ := ℓ) (ρ0 := ρ0) (y := m) (by omega)).2
    unfold IsShort at h2
    rw [rho_succ]
    have h3 : (m + 1 - y) * ℓ = (m - y) * ℓ + ℓ := by
      rw [show m + 1 - y = (m - y) + 1 by omega, Nat.add_mul, one_mul]
    have h4 := le_nxt (w := w) (k := k) (rho w k ρ0 m)
    rw [h3]
    omega

/-- The end of the run lies in the positions. -/
theorem runEnd_le {ρ0 : ℕ} (h : ρ0 ≤ w.length - k) : runEnd w k ℓ ρ0 ≤ w.length - k :=
  rho_le h _

/-- A mark of the run is a mark. -/
theorem node_rho_mem_marks {ρ0 : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length) (y : ℕ) :
    node w k (rho w k ρ0 y) ∈ marks w k := by
  have hm := rho_marked h y
  exact mem_filter.2 ⟨node_mem_facs (by have := hm.1; omega), hm.2⟩

/-! ### Lemma 5.5, case (1) -/

/-- Lemma 5.5(1): if the marks of the run are distinct, then `q + 1 ≤ #marks`. -/
theorem run_noRep {ρ0 : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length)
    (hrep : ¬ Rep w k ℓ ρ0) : runLen w k ℓ ρ0 + 1 ≤ (marks w k).card := by
  have hinj : Set.InjOn (fun y => node w k (rho w k ρ0 y)) (range (runLen w k ℓ ρ0 + 1)) := by
    intro y hy y' hy' he
    simp only [coe_range, Set.mem_Iio] at hy hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hrep ⟨y', by omega, y, hl, he⟩
    · exact hrep ⟨y, by omega, y', hl, he.symm⟩
  have := card_le_card_of_injOn _ (fun y _ => node_rho_mem_marks h hkT y) hinj
  simpa using this

/-! ### Lemma 5.5, case (2) -/

/-- The defining properties of `y₁ < y₂` in case (2). -/
theorem runY_spec {ρ0 : ℕ} (hrep : Rep w k ℓ ρ0) :
    runY2 w k ℓ ρ0 ≤ runLen w k ℓ ρ0 ∧ runY1 w k ℓ ρ0 < runY2 w k ℓ ρ0 ∧
      node w k (rho w k ρ0 (runY1 w k ℓ ρ0)) = node w k (rho w k ρ0 (runY2 w k ℓ ρ0)) ∧
      (∀ y y', y < y' → y' < runY2 w k ℓ ρ0 →
        node w k (rho w k ρ0 y) ≠ node w k (rho w k ρ0 y')) ∧
      (∀ y', y' < runY1 w k ℓ ρ0 →
        node w k (rho w k ρ0 y') ≠ node w k (rho w k ρ0 (runY2 w k ℓ ρ0))) := by
  have e2 : runY2 w k ℓ ρ0 = Nat.find hrep := by simp [runY2, hrep]
  have e1 : runY1 w k ℓ ρ0 = Nat.find (Nat.find_spec hrep).2 := by simp [runY1, hrep]
  have s2 := Nat.find_spec hrep
  have s1 := Nat.find_spec (Nat.find_spec hrep).2
  refine ⟨e2 ▸ s2.1, by rw [e1, e2]; exact s1.1, by rw [e1, e2]; exact s1.2, ?_, ?_⟩
  · intro y y' hyy' hy' he
    rw [e2] at hy'
    exact Nat.find_min hrep hy' ⟨by have := s2.1; omega, y, hyy', he⟩
  · intro y' hy' he
    rw [e1] at hy'
    exact Nat.find_min (Nat.find_spec hrep).2 hy' ⟨by rw [← e2]; have := s1.1; omega,
      by rw [← e2]; exact he⟩

/-- Lemma 5.5(2): `y₂ ≤ #marks`, since `μ_0, …, μ_{y₂ - 1}` are distinct. -/
theorem runY2_le {ρ0 : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length) (hrep : Rep w k ℓ ρ0) :
    runY2 w k ℓ ρ0 ≤ (marks w k).card := by
  obtain ⟨-, -, -, hd, -⟩ := runY_spec hrep
  have hinj : Set.InjOn (fun y => node w k (rho w k ρ0 y)) (range (runY2 w k ℓ ρ0)) := by
    intro y hy y' hy' he
    simp only [coe_range, Set.mem_Iio] at hy hy'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hd y y' hl hy' he
    · exact hd y' y hl hy he.symm
  have := card_le_card_of_injOn _ (fun y _ => node_rho_mem_marks h hkT y) hinj
  simpa using this

/-- In a window of `β + 1` consecutive marks of the run, two coincide (`β ≥ #marks`). -/
theorem exists_window_rep {ρ0 β : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length)
    (hβ : (marks w k).card ≤ β) (y : ℕ) :
    ∃ j j', y ≤ j ∧ j < j' ∧ j' ≤ y + β ∧ node w k (rho w k ρ0 j) = node w k (rho w k ρ0 j') := by
  have hlt : (marks w k).card < (range (β + 1)).card := by simp; omega
  obtain ⟨d, hd, d', hd', hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun d => node w k (rho w k ρ0 (y + d))) (fun d _ => node_rho_mem_marks h hkT _)
  simp only [mem_range] at hd hd'
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨y + d, y + d', by omega, by omega, by omega, he⟩
  · exact ⟨y + d', y + d, by omega, by omega, by omega, he.symm⟩

/-- (5.1) along a run: equal marks `μ_j = μ_{j'}` give the period `ρ_{j'} - ρ_j` on
`[ρ_j, ρ_{j'} + k)`. -/
theorem periodOn_rho {ρ0 j j' : ℕ} (hjj : j ≤ j')
    (he : node w k (rho w k ρ0 j) = node w k (rho w k ρ0 j')) :
    PeriodOn w (rho w k ρ0 j' - rho w k ρ0 j) (rho w k ρ0 j) (rho w k ρ0 j' + k) :=
  periodOn_of_take_eq (rho_mono ρ0 hjj) he

/-- Lemma 5.5(2), the periodicity: in case (2), with `β ≥ #marks` and `2βℓ ≤ k`, the word has
period `π = ρ_{y₂} - ρ_{y₁}` on `[ρ_{y₁}, ρ_q + π)`; moreover `1 ≤ π ≤ βℓ`,
`ρ_{y₁} ≤ ρ_0 + (β - 1)ℓ` and `ρ_{y₁} ≤ ρ_q`. -/
theorem run_rep {ρ0 β : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length)
    (hβ : (marks w k).card ≤ β) (hℓ : 2 * β * ℓ ≤ k) (hrep : Rep w k ℓ ρ0) :
    1 ≤ runPer w k ℓ ρ0 ∧ runPer w k ℓ ρ0 ≤ β * ℓ ∧
      runStart w k ℓ ρ0 ≤ ρ0 + (β - 1) * ℓ ∧ runStart w k ℓ ρ0 ≤ runEnd w k ℓ ρ0 ∧
      PeriodOn w (runPer w k ℓ ρ0) (runStart w k ℓ ρ0)
        (runEnd w k ℓ ρ0 + runPer w k ℓ ρ0) := by
  obtain ⟨h2q, h12, he12, -, -⟩ := runY_spec hrep
  have h2β := runY2_le h hkT hrep
  have hT : ∀ y, rho w k ρ0 y + k ≤ w.length := fun y => by
    have := rho_le h.1 y; omega
  have hπ1 : rho w k ρ0 (runY1 w k ℓ ρ0) < rho w k ρ0 (runY2 w k ℓ ρ0) :=
    rho_strictMono (ℓ := ℓ) h12 h2q
  have hπ2 : rho w k ρ0 (runY2 w k ℓ ρ0) ≤
      rho w k ρ0 (runY1 w k ℓ ρ0) + (runY2 w k ℓ ρ0 - runY1 w k ℓ ρ0) * ℓ :=
    rho_sub_le (ℓ := ℓ) h12.le h2q
  have hπβ : (runY2 w k ℓ ρ0 - runY1 w k ℓ ρ0) * ℓ ≤ β * ℓ :=
    Nat.mul_le_mul_right _ (by omega)
  have hs0 : rho w k ρ0 (runY1 w k ℓ ρ0) ≤ rho w k ρ0 0 + (runY1 w k ℓ ρ0 - 0) * ℓ :=
    rho_sub_le (ℓ := ℓ) (Nat.zero_le _) (by omega)
  have hs0' : (runY1 w k ℓ ρ0 - 0) * ℓ ≤ (β - 1) * ℓ := Nat.mul_le_mul_right _ (by omega)
  have hsq : rho w k ρ0 (runY1 w k ℓ ρ0) ≤ rho w k ρ0 (runLen w k ℓ ρ0) :=
    rho_mono ρ0 (by omega)
  have hper : runPer w k ℓ ρ0 = rho w k ρ0 (runY2 w k ℓ ρ0) - rho w k ρ0 (runY1 w k ℓ ρ0) := rfl
  have hstart : runStart w k ℓ ρ0 = rho w k ρ0 (runY1 w k ℓ ρ0) := rfl
  have hend : runEnd w k ℓ ρ0 = rho w k ρ0 (runLen w k ℓ ρ0) := rfl
  rw [hper, hstart, hend]
  refine ⟨by omega, by omega, by simp only [rho_zero] at hs0 ⊢; omega, hsq, ?_⟩
  have hβ1 : 1 ≤ β := le_trans (card_pos.2 ⟨_, node_rho_mem_marks h hkT 0⟩) hβ
  have hbase : PeriodOn w (rho w k ρ0 (runY2 w k ℓ ρ0) - rho w k ρ0 (runY1 w k ℓ ρ0))
      (rho w k ρ0 (runY1 w k ℓ ρ0)) (rho w k ρ0 (runY2 w k ℓ ρ0) + k) :=
    periodOn_rho h12.le he12
  by_cases hq : runY1 w k ℓ ρ0 + β ≤ runLen w k ℓ ρ0
  · -- the chain of windows `J_y`, carrying the period `π`
    have claim : ∀ y, runY1 w k ℓ ρ0 ≤ y → y + β ≤ runLen w k ℓ ρ0 →
        PeriodOn w (rho w k ρ0 (runY2 w k ℓ ρ0) - rho w k ρ0 (runY1 w k ℓ ρ0))
          (rho w k ρ0 (runY1 w k ℓ ρ0)) (rho w k ρ0 (y + 1) + k) := by
      intro y hy
      induction y, hy using Nat.le_induction with
      | base =>
        intro _
        have : rho w k ρ0 (runY1 w k ℓ ρ0 + 1) ≤ rho w k ρ0 (runY2 w k ℓ ρ0) :=
          rho_mono ρ0 (show runY1 w k ℓ ρ0 + 1 ≤ runY2 w k ℓ ρ0 by omega)
        exact hbase.mono le_rfl (by omega)
      | succ y hy ih =>
        intro hyq
        have ih' := ih (by omega)
        obtain ⟨j, j', hj, hjj, hj', he⟩ := exists_window_rep h hkT hβ (y + 1)
        have hp' := periodOn_rho (w := w) (k := k) (ρ0 := ρ0) hjj.le he
        have hjm : rho w k ρ0 j < rho w k ρ0 j' := rho_strictMono (ℓ := ℓ) hjj (by omega)
        have h1 : rho w k ρ0 (y + 1) ≤ rho w k ρ0 j := rho_mono ρ0 hj
        have h1' : rho w k ρ0 (runY1 w k ℓ ρ0) ≤ rho w k ρ0 (y + 1) := rho_mono ρ0 (by omega)
        have h2 : rho w k ρ0 (y + 1 + 1) ≤ rho w k ρ0 j' := rho_mono ρ0 (by omega)
        have h3 : rho w k ρ0 j' ≤ rho w k ρ0 (y + 1) + (j' - (y + 1)) * ℓ :=
          rho_sub_le (ℓ := ℓ) (by omega) (by omega)
        have h3' : (j' - (y + 1)) * ℓ ≤ β * ℓ := Nat.mul_le_mul_right _ (by omega)
        have hβℓ : β * ℓ + β * ℓ ≤ k := by nlinarith
        have hg := periodOn_glue ih' hp' (by omega) (by omega) (by omega) (by omega) (hT j')
        exact hg.mono le_rfl (by omega)
    have hc := claim (runLen w k ℓ ρ0 - β) (by omega) (by omega)
    have h4 : rho w k ρ0 (runLen w k ℓ ρ0) ≤ rho w k ρ0 (runLen w k ℓ ρ0 - β + 1) +
        (runLen w k ℓ ρ0 - (runLen w k ℓ ρ0 - β + 1)) * ℓ :=
      rho_sub_le (ℓ := ℓ) (by omega) le_rfl
    have h4' : (runLen w k ℓ ρ0 - (runLen w k ℓ ρ0 - β + 1)) * ℓ ≤ (β - 1) * ℓ :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : (β - 1) * ℓ + β * ℓ ≤ k := by
      have : (β - 1) * ℓ ≤ β * ℓ := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact hc.mono le_rfl (by omega)
  · have h4 : rho w k ρ0 (runLen w k ℓ ρ0) ≤ rho w k ρ0 (runY2 w k ℓ ρ0) +
        (runLen w k ℓ ρ0 - runY2 w k ℓ ρ0) * ℓ :=
      rho_sub_le (ℓ := ℓ) h2q le_rfl
    have h4' : (runLen w k ℓ ρ0 - runY2 w k ℓ ρ0) * ℓ ≤ (β - 1) * ℓ :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : (β - 1) * ℓ + β * ℓ ≤ k := by
      have : (β - 1) * ℓ ≤ β * ℓ := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact hbase.mono le_rfl (by omega)

/-- Lemma 5.5(1), the length bound: in case (1), `ρ_q ≤ ρ_0 + (β - 1)ℓ`. -/
theorem runEnd_le_of_noRep {ρ0 β : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length)
    (hβ : (marks w k).card ≤ β) (hrep : ¬ Rep w k ℓ ρ0) :
    runEnd w k ℓ ρ0 ≤ ρ0 + (β - 1) * ℓ := by
  have h1 := run_noRep h hkT hrep
  have h2 : rho w k ρ0 (runLen w k ℓ ρ0) ≤ rho w k ρ0 0 + (runLen w k ℓ ρ0 - 0) * ℓ :=
    rho_sub_le (Nat.zero_le _) le_rfl
  have h3 : (runLen w k ℓ ρ0 - 0) * ℓ ≤ (β - 1) * ℓ := Nat.mul_le_mul_right _ (by omega)
  simp only [rho_zero] at h2
  unfold runEnd
  omega

/-- In case (2) the starting point `ρ_{y₁}` of the periodic part is at most `ρ_q`. -/
theorem runStart_le_runEnd {ρ0 : ℕ} (hrep : Rep w k ℓ ρ0) :
    runStart w k ℓ ρ0 ≤ runEnd w k ℓ ρ0 :=
  rho_mono ρ0 (le_trans (runY_spec hrep).2.1.le (runY_spec hrep).1)

end FG

end CycleProductsFactorComplexityAffineWalks
