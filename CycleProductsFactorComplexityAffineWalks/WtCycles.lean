/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Walks
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.Card

/-!
# Erasing one simple cycle from a walk

The inductive step of Lemma 1.1 of the written proof: a walk with more edges than there are vertices
splits as `W₁ ++ C ++ W₂` with `C` a simple cycle and `W₁ ++ W₂` again a walk. The written proof
picks a repeated vertex pair `y_i = y_j` with `j - i` least; here we skip first edges as long as the
rest of the walk still has a repeated source, and then take the cycle from the first remaining edge
up to the next occurrence of its source. We also record that simple cycles have at most `|V|` edges,
so that, for finitely many edges, the simple cycles of a component form a finite set.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v} {G : SlopeGraph.{u, v} V E}

/-- Splitting a walk with given ends at a point of the word; used to cut a walk around the
erased cycle in Lemma 1.1. -/
theorem wt_walkFrom_append_iff {x y : V} {P Q : List E} :
    G.WalkFrom x y (P ++ Q) ↔ ∃ m, G.WalkFrom x m P ∧ G.WalkFrom m y Q := by
  constructor
  · intro h
    induction P generalizing x with
    | nil => exact ⟨x, rfl, h⟩
    | cons e P ih =>
      obtain ⟨m, h1, h2⟩ := ih h.2
      exact ⟨m, ⟨h.1, h1⟩, h2⟩
  · rintro ⟨m, h1, h2⟩
    exact h1.append h2

/-- A nonempty closed walk with pairwise distinct sources is a simple cycle: the form in which
Lemma 1.1 recognises the erased cycle. -/
theorem wt_isSimpleCycle_of_walkFrom {z : V} {C : List E} (h : G.WalkFrom z z C)
    (hne : C ≠ []) (hnd : (C.map G.src).Nodup) : G.IsSimpleCycle C := by
  refine ⟨hne, h.isWalk, hnd, ?_⟩
  have hlen : 0 < C.length := List.length_pos_iff.2 hne
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  have h1 := h.tgt_getElem_last hlen
  have h2 := h.src_getElem_zero hlen
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
  simp [h1, h2]

/-- Lemma 1.1, one step: a walk from `x` to `y` whose sources repeat contains a simple cycle
`C` as a factor, `L = W₁ ++ C ++ W₂`, and `W₁`, `W₂` still join `x` to `y` through a common
vertex `z`. -/
theorem wt_exists_cycle_of_not_nodup {x y : V} {L : List E} (hL : G.WalkFrom x y L)
    (hnd : ¬ (L.map G.src).Nodup) :
    ∃ W₁ C W₂ : List E, ∃ z : V, L = W₁ ++ C ++ W₂ ∧ G.IsSimpleCycle C ∧
      G.WalkFrom x z W₁ ∧ G.WalkFrom z y W₂ := by
  induction L generalizing x with
  | nil => exact absurd List.nodup_nil hnd
  | cons e L ih =>
    obtain ⟨hex, hL'⟩ := hL
    by_cases h' : (L.map G.src).Nodup
    · have hmem : G.src e ∈ L.map G.src := by
        by_contra hm
        exact hnd (by simpa using List.nodup_cons.2 ⟨hm, h'⟩)
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
      rw [List.length_map] at hk
      rw [List.getElem_map] at hkeq
      rw [← List.take_append_drop k L] at hL'
      obtain ⟨m, h1, h2⟩ := wt_walkFrom_append_iff.1 hL'
      have hm : m = x := by
        rw [List.drop_eq_getElem_cons hk] at h2
        rw [← h2.1, hkeq, hex]
      subst hm
      refine ⟨[], e :: L.take k, L.drop k, m, by simp, ?_, rfl, h2⟩
      refine wt_isSimpleCycle_of_walkFrom (z := m) ⟨hex, h1⟩ (List.cons_ne_nil _ _) ?_
      rw [List.map_cons, List.nodup_cons, List.map_take]
      refine ⟨fun hin => ?_, (List.take_sublist k _).nodup h'⟩
      have hdisj := List.disjoint_take_drop h' (le_refl k)
      have hin2 : G.src e ∈ (L.map G.src).drop k := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]
        simp [hkeq]
      exact hdisj hin hin2
    · obtain ⟨W₁, C, W₂, z, hLeq, hC, h1, h2⟩ := ih hL' h'
      exact ⟨e :: W₁, C, W₂, z, by simp [hLeq], hC, ⟨hex, h1⟩, h2⟩

/-- On a finite vertex type a simple cycle has at most `|V|` edges (its sources are distinct); this
bounds `|C_j|` in Lemma 1.1 and, for a finite edge type, makes the simple cycles finite in
number. -/
theorem IsSimpleCycle.wt_length_le [Fintype V] {C : List E} (h : G.IsSimpleCycle C) :
    C.length ≤ Fintype.card V := by
  simpa using h.2.2.1.length_le_card

/-- Lemma 1.1, one step, for walks: a walk with more than `|V|` edges is `W₁ ++ C ++ W₂` with
`C` a simple cycle and `W₁ ++ W₂` a walk. -/
theorem wt_exists_cycle_split [Fintype V] {W : List E} (hW : G.IsWalk W)
    (hlen : Fintype.card V < W.length) :
    ∃ W₁ C W₂ : List E, W = W₁ ++ C ++ W₂ ∧ G.IsSimpleCycle C ∧ G.IsWalk (W₁ ++ W₂) := by
  cases W with
  | nil => simp at hlen
  | cons e P =>
    have hwf := hW.walkFrom_cons
    have hnd : ¬ ((e :: P).map G.src).Nodup := by
      intro hnd
      have := hnd.length_le_card
      rw [List.length_map] at this
      omega
    obtain ⟨W₁, C, W₂, z, hEq, hC, h1, h2⟩ := wt_exists_cycle_of_not_nodup hwf hnd
    exact ⟨W₁, C, W₂, hEq, hC, (h1.append h2).isWalk⟩

/-- The simple cycles all of whose edges satisfy a predicate (for us: lie in one component)
form a finite set, so they can be the rows of Gordan's theorem in Lemma 1.3. -/
theorem wt_finite_simpleCycles [Fintype V] [Finite E] (Q : E → Prop) :
    {C : List E | G.IsSimpleCycle C ∧ ∀ e ∈ C, Q e}.Finite :=
  (List.finite_length_le E (Fintype.card V)).subset fun _ hC => hC.1.wt_length_le

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
