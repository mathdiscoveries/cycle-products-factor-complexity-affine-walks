/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Component
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Filter.Finite

/-!
# Tools for the reduction to one component (Section 4)

The ingredients of the proof of Lemma 4.2 of the written proof:

* `factorCount_drop_take_le`: factors of a piece of a word are factors of the word;
* `SlopeGraph.abs_states_le`: Lemma 4.1, the growth bound for states along a walk, with the
  constant `rdGrowth = 1 + ∑ₑ aₑ + ∑ₑ |bₑ|` in place of `a⁺` and `b⁺`;
* `SlopeGraph.inComp_of_run`: the edges of a stretch of a walk that never leaves a strongly
  connected component lie in that component;
* `SlopeGraph.src_ne_of_cut`: a walk leaves a component through a given vertex at most once;
* `exists_runs`: the cutting of a walk into at most `|V| + 1` runs, stated for an abstract set
  of cut positions;
* `exists_subseq_run`: the passage to subsequences of the written proof, which selects the first
  run whose length divided by `n` tends to infinity.

The written proof cuts each walk at the edges joining two different components. Here the cut
positions are the edges `e` of the walk such that `src e` is not reachable from `tgt e`; every
other edge has both ends in one component, so the walk is cut into runs, each inside one
component (a run may be empty). Instead of limits in `[0, ∞]` along subsequences, the selection
works with explicit bounds `len ≤ C * n` along a subsequence `φ` and with
`∀ D, ∀ᶠ k, D * n < len`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Filter

/-- Factors of a contiguous piece of a word are factors of the word: this gives (R3) for the
selected run in the proof of Lemma 4.2. -/
theorem factorCount_drop_take_le {E : Type v} [DecidableEq E] (W : List E) (a b n : ℕ)
    (h : a + b ≤ W.length) : factorCount ((W.drop a).take b) n ≤ factorCount W n := by
  unfold factorCount
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_image, Finset.mem_range] at hu ⊢
  obtain ⟨i, hi, rfl⟩ := hu
  have hlen : ((W.drop a).take b).length = b := by simp; omega
  rw [hlen] at hi
  refine ⟨a + i, by omega, ?_⟩
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

namespace SlopeGraph

variable {V : Type u} {E : Type v}

/-- The growth constant `1 + ∑ₑ aₑ + ∑ₑ |bₑ|`, used in Lemma 4.1 in place of `a⁺` and `b⁺`: it
is at least `1`, every slope and every `|bₑ|`. -/
noncomputable def rdGrowth [Fintype E] (G : SlopeGraph.{u, v} V E) (b : E → ℚ) : ℝ :=
  1 + ∑ e, ((G.slope e : ℚ) : ℝ) + ∑ e, |((b e : ℚ) : ℝ)|

section Growth

variable [Fintype E] (G : SlopeGraph.{u, v} V E) (b : E → ℚ)

/-- The growth constant is at least `1` (Lemma 4.1 needs `a⁺ ≥ 1`). -/
theorem one_le_rdGrowth : 1 ≤ G.rdGrowth b := by
  unfold rdGrowth
  have h1 : 0 ≤ ∑ e, ((G.slope e : ℚ) : ℝ) :=
    Finset.sum_nonneg fun e _ => by exact_mod_cast (G.slope_pos e).le
  have h2 : 0 ≤ ∑ e, |((b e : ℚ) : ℝ)| := Finset.sum_nonneg fun e _ => abs_nonneg _
  linarith

/-- Every slope is at most the growth constant (the role of `a⁺` in Lemma 4.1). -/
theorem slope_le_rdGrowth (e : E) : ((G.slope e : ℚ) : ℝ) ≤ G.rdGrowth b := by
  unfold rdGrowth
  have h1 : ((G.slope e : ℚ) : ℝ) ≤ ∑ e, ((G.slope e : ℚ) : ℝ) :=
    Finset.single_le_sum (f := fun e => ((G.slope e : ℚ) : ℝ))
      (fun e _ => by exact_mod_cast (G.slope_pos e).le) (Finset.mem_univ e)
  have h2 : 0 ≤ ∑ e, |((b e : ℚ) : ℝ)| := Finset.sum_nonneg fun e _ => abs_nonneg _
  linarith

/-- Every `|bₑ|` is at most the growth constant (the role of `b⁺` in Lemma 4.1). -/
theorem abs_b_le_rdGrowth (e : E) : |((b e : ℚ) : ℝ)| ≤ G.rdGrowth b := by
  unfold rdGrowth
  have h1 : 0 ≤ ∑ e, ((G.slope e : ℚ) : ℝ) :=
    Finset.sum_nonneg fun e _ => by exact_mod_cast (G.slope_pos e).le
  have h2 : |((b e : ℚ) : ℝ)| ≤ ∑ e, |((b e : ℚ) : ℝ)| :=
    Finset.single_le_sum (f := fun e => |((b e : ℚ) : ℝ)|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ e)
  linarith

/-- Lemma 4.1: states along a walk satisfy `|x_t| ≤ M^t (|x_0| + t)`, with the growth constant
`M = rdGrowth` (which bounds both `a⁺` and `b⁺`). -/
theorem abs_states_le {W : List E} {x : ℕ → ℚ} (hx : G.States b W x) :
    ∀ t, t ≤ W.length →
      |((x t : ℚ) : ℝ)| ≤ G.rdGrowth b ^ t * (|((x 0 : ℚ) : ℝ)| + t) := by
  have hM := G.one_le_rdGrowth b
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    have hlt : t < W.length := by omega
    have hrec := hx t hlt
    have ha := G.slope_le_rdGrowth b W[t]
    have hb := G.abs_b_le_rdGrowth b W[t]
    have hpos : (0 : ℝ) < ((G.slope W[t] : ℚ) : ℝ) := by exact_mod_cast G.slope_pos W[t]
    set M := G.rdGrowth b
    have hMt : M ≤ M ^ (t + 1) := le_self_pow₀ hM (by omega)
    have hx0 : 0 ≤ |((x 0 : ℚ) : ℝ)| := abs_nonneg _
    have hMp : 1 ≤ M ^ t := one_le_pow₀ hM
    rw [hrec]
    push_cast
    calc |((G.slope W[t] : ℚ) : ℝ) * ((x t : ℚ) : ℝ) + ((b W[t] : ℚ) : ℝ)|
        ≤ ((G.slope W[t] : ℚ) : ℝ) * |((x t : ℚ) : ℝ)| + |((b W[t] : ℚ) : ℝ)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hpos]
      _ ≤ M * (M ^ t * (|((x 0 : ℚ) : ℝ)| + t)) + M := by
          gcongr
      _ ≤ M ^ (t + 1) * (|((x 0 : ℚ) : ℝ)| + (t + 1)) := by
          rw [pow_succ]
          nlinarith

end Growth

variable (G : SlopeGraph.{u, v} V E)

/-- Consecutive edges of a walk: the target of edge `t` is the source of edge `t + 1`. -/
theorem walk_tgt_eq_src {W : List E} (hW : G.IsWalk W) {t : ℕ} (ht : t + 1 < W.length) :
    G.tgt W[t] = G.src W[t + 1] :=
  List.isChain_iff_getElem.1 hW t ht

/-- Along a walk, the vertex at time `s` reaches the vertex at every later time `t`; this is
the reachability used in Section 4 to see that the times spent in a component form an
interval. -/
theorem walk_reach_src {W : List E} (hW : G.IsWalk W) {s : ℕ} :
    ∀ t (hst : s ≤ t) (ht : t < W.length),
      G.Reach (G.src (W[s]'(lt_of_le_of_lt hst ht))) (G.src W[t]) := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => intro _; exact Relation.ReflTransGen.refl
  | succ t hst ih =>
    intro ht
    exact (ih (by omega)).tail ⟨W[t], rfl, G.walk_tgt_eq_src hW ht⟩

/-- A walk leaves the component of a vertex at most once through that vertex: if `src` is not
reachable from `tgt` for the edge at time `s`, the source of that edge does not occur again as
a source at a later time `t`. This bounds the number of cut positions by `|V|`. -/
theorem src_ne_of_cut {W : List E} (hW : G.IsWalk W) {s t : ℕ} (hst : s < t)
    (ht : t < W.length)
    (hcut : ¬ G.Reach (G.tgt (W[s]'(hst.trans ht))) (G.src (W[s]'(hst.trans ht)))) :
    G.src (W[s]'(hst.trans ht)) ≠ G.src W[t] := by
  intro heq
  apply hcut
  rw [G.walk_tgt_eq_src hW (by omega), heq]
  exact G.walk_reach_src hW t hst ht

/-- A stretch `[a, c)` of a walk none of whose edges is a cut (each target reaches the source)
lies in one strongly connected component: every edge of it is in the component of the vertex
at time `a`. These stretches are the walks `W_ν` of the proof of Lemma 4.2. -/
theorem inComp_of_run {W : List E} (hW : G.IsWalk W) {a c : ℕ}
    (hrun : ∀ t, a ≤ t → t < c → ∀ ht : t < W.length, G.Reach (G.tgt W[t]) (G.src W[t]))
    {s : ℕ} (has : a ≤ s) (hsc : s < c) (hs : s < W.length) :
    G.InComp (G.src (W[a]'(lt_of_le_of_lt has hs))) W[s] := by
  have back : ∀ t (hat : a ≤ t), t < c → ∀ ht : t < W.length,
      G.Reach (G.src W[t]) (G.src (W[a]'(lt_of_le_of_lt hat ht))) := by
    intro t hat
    induction t, hat using Nat.le_induction with
    | base => intro _ _; exact Relation.ReflTransGen.refl
    | succ t hat ih =>
      intro htc ht
      rw [← G.walk_tgt_eq_src hW ht]
      exact (hrun t hat (by omega) (by omega)).trans (ih (by omega) (by omega))
  have fwd := G.walk_reach_src hW s has hs
  have bk := back s has hsc hs
  have edge : G.Reach (G.src W[s]) (G.tgt W[s]) :=
    Relation.ReflTransGen.single ⟨W[s], rfl, rfl⟩
  exact ⟨fwd, bk, fwd.trans edge, (hrun s has hsc hs).trans bk⟩

end SlopeGraph

/-- The next stopping time `min {t ≥ s : P t}`: in the cutting of a walk into runs, `P t` says
that `t` is a cut position or lies beyond the end of the walk. -/
noncomputable def rdNext (P : ℕ → Prop) (s : ℕ) : ℕ :=
  sInf {t | s ≤ t ∧ P t}

/-- The start times of the successive runs: `0`, and one past each stopping time. -/
noncomputable def rdStart (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | j + 1 => rdNext P (rdStart P j) + 1

/-- The stopping time after `s` exists when `P` holds from `L` on, and it is a time `≥ s` at
which `P` holds. -/
theorem rdNext_spec (P : ℕ → Prop) (L : ℕ) (hP : ∀ t, L ≤ t → P t) (s : ℕ) :
    s ≤ rdNext P s ∧ P (rdNext P s) :=
  Nat.sInf_mem (s := {t | s ≤ t ∧ P t}) ⟨max s L, le_max_left _ _, hP _ (le_max_right _ _)⟩

/-- Before the stopping time after `s`, `P` fails: a run contains no cut position. -/
theorem not_of_lt_rdNext (P : ℕ → Prop) {s t : ℕ} (hs : s ≤ t) (ht : t < rdNext P s) :
    ¬ P t :=
  fun h => absurd (Nat.sInf_le (show t ∈ {t | s ≤ t ∧ P t} from ⟨hs, h⟩)) (not_le.2 ht)

/-- The decomposition `W = W₁ f₁ W₂ f₂ ⋯ f_{g-1} W_g` of the proof of Lemma 4.2, for an abstract
set `P` of cut positions (which contains every `t ≥ L`) with fewer than `N + 1` cut positions
below `L` (no strictly increasing sequence of `N + 1` of them). The runs have lengths `len j`
and the run `j` starts at `∑_{μ<j} (len μ + 1)`; it contains no cut position. Counting one more
position after each run, the runs `0, …, N` reach at least up to `L`. -/
theorem exists_runs (P : ℕ → Prop) (L N : ℕ) (hP : ∀ t, L ≤ t → P t)
    (hN : ∀ c : ℕ → ℕ, StrictMono c → (∀ j ≤ N, c j < L ∧ P (c j)) → False) :
    ∃ len : ℕ → ℕ, L ≤ ∑ j ∈ Finset.range (N + 1), (len j + 1) ∧
      ∀ j t, ∑ μ ∈ Finset.range j, (len μ + 1) ≤ t →
        t < ∑ μ ∈ Finset.range j, (len μ + 1) + len j → ¬ P t := by
  have hle : ∀ s, s ≤ rdNext P s := fun s => (rdNext_spec P L hP s).1
  have ha : ∀ j, ∑ μ ∈ Finset.range j, (rdNext P (rdStart P μ) - rdStart P μ + 1) =
      rdStart P j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have := hle (rdStart P j)
      show _ = rdNext P (rdStart P j) + 1
      omega
  refine ⟨fun j => rdNext P (rdStart P j) - rdStart P j, ?_, ?_⟩
  · rw [ha]
    by_contra hcon
    push Not at hcon
    have hmono : Monotone (rdStart P) :=
      monotone_nat_of_le_succ fun j => by
        show rdStart P j ≤ rdNext P (rdStart P j) + 1
        have := hle (rdStart P j)
        omega
    apply hN (fun j => rdNext P (rdStart P j))
    · refine strictMono_nat_of_lt_succ fun j => ?_
      show rdNext P (rdStart P j) < rdNext P (rdNext P (rdStart P j) + 1)
      have := hle (rdNext P (rdStart P j) + 1)
      omega
    · intro j hj
      refine ⟨?_, (rdNext_spec P L hP _).2⟩
      have h1 : rdStart P (j + 1) ≤ rdStart P (N + 1) := hmono (by omega)
      have h2 : rdStart P (j + 1) = rdNext P (rdStart P j) + 1 := rfl
      omega
  · intro j t h1 h2
    simp only [ha] at h1 h2
    exact not_of_lt_rdNext P h1 (by have := hle (rdStart P j); omega)

/-- The selection of the proof of Lemma 4.2 (the passage to infinite subsets with limits in
`[0, ∞]`): given run lengths `len i j` (`j ≤ N`) such that, for every `C`, eventually some run
is longer than `C * n i`, there are a subsequence `φ`, an index `j₀ ≤ N` and a constant `C`
such that along `φ` the runs before `j₀` have length at most `C * n` while, for every natural
number `D`, run `j₀` eventually has length greater than `D * n`. For positive `n` this says that
its length divided by `n` tends to infinity. -/
theorem exists_subseq_run (N : ℕ) (len : ℕ → ℕ → ℕ) (n : ℕ → ℕ)
    (H : ∀ C : ℕ, ∀ᶠ i in atTop, ∃ j ≤ N, C * n i < len i j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j₀ ≤ N, ∃ C : ℕ,
      (∀ k, ∀ j < j₀, len (φ k) j ≤ C * n (φ k)) ∧
      ∀ D : ℕ, ∀ᶠ k in atTop, D * n (φ k) < len (φ k) j₀ := by
  have key : ∀ m, (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : ℕ,
      ∀ k, ∀ j < m, j ≤ N → len (φ k) j ≤ C * n (φ k)) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j₀ ≤ N, ∃ C : ℕ,
        (∀ k, ∀ j < j₀, len (φ k) j ≤ C * n (φ k)) ∧
        ∀ D : ℕ, ∀ᶠ k in atTop, D * n (φ k) < len (φ k) j₀ := by
    intro m
    induction m with
    | zero => exact Or.inl ⟨id, strictMono_id, 0, fun k j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      rcases ih with ⟨φ, hφ, C, hC⟩ | hc
      · by_cases hm : m ≤ N
        · by_cases hb : ∃ D : ℕ, ∃ᶠ k in atTop, len (φ k) m ≤ D * n (φ k)
          · obtain ⟨D, hD⟩ := hb
            obtain ⟨ψ, hψ, hψD⟩ := extraction_of_frequently_atTop hD
            refine Or.inl ⟨φ ∘ ψ, hφ.comp hψ, max C D, fun k j hj hjN => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
            · exact (hC (ψ k) j hj hjN).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
            · exact (hψD k).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
          · simp only [not_exists, not_frequently, not_le] at hb
            exact Or.inr ⟨φ, hφ, m, hm, C, fun k j hj => hC k j hj (by omega), hb⟩
        · exact Or.inl ⟨φ, hφ, C, fun k j hj hjN => hC k j (by omega) hjN⟩
      · exact Or.inr hc
  rcases key (N + 1) with ⟨φ, hφ, C, hC⟩ | hc
  · exfalso
    obtain ⟨k, j, hjN, hk⟩ := (hφ.tendsto_atTop.eventually (H C)).exists
    exact absurd (hC k j (by omega) hjN) (not_le.2 hk)
  · exact hc

/-- Pigeonhole along `ℕ`: a sequence with values in a finite type takes some value infinitely
often. Used to fix the component (and the vertex `w`) of the selected run. -/
theorem exists_frequently_eq {α : Type u} [Finite α] (f : ℕ → α) :
    ∃ a, ∃ᶠ k in atTop, f k = a := by
  by_contra h
  simp only [not_exists, not_frequently] at h
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 h).exists
  exact hk (f k) rfl

end CycleProductsFactorComplexityAffineWalks
