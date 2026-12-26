/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyGroups
public import Mathlib.Data.List.GetD

/-!
# The coordinates of the system at one scale (Proposition 8.2, first part)

At one scale, with the boundary times `t_j` (`FG.gt`) and a cut-off `N` (the number of
groups):

* `tripList`: the list of the distinct triples of the groups `j < N`; its length is at most
  `P = (β' + 1)^{β + 1} β` by Lemma 6.5(c) (`FG.card_image_shape_le`), and `tripAt τ` is its
  `τ`-th entry (`(0, 0, 0)` beyond its end), `tauOf j` the position of the triple of group `j`;
* `delta`: `δ = den(x_0) ∏_{τ < P} den(Q^in_τ) den(Q^out_τ)`;
* `coord`: `Y_0 = δ (x_0 - g(W_*))`, `Y_{2τ+1} = δ R_τ`, `Y_{2τ+2} = δ Q^out_τ`.

The lemmas: under `GlobalOK` and `ScaleOK` with `B, B₁ ≥ 0`, if `c_j k + k < T` for every `j ≤ N`,
then `t_j < T - k` and `t_j ≤ c_j k` for every `j ≤ N` (`ScaleOK.gt_good`); the list facts; and
(S1) at one scale (`ScaleOK.S1_at`). The height, integrality and size bounds of the coordinates
are in `SyCoords` and `SyAssembly`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace SlopeGraph

variable {V : Type u} {E : Type v} [DecidableEq E] (G : SlopeGraph.{u, v} V E) (b : E → ℚ)

open FG

/-- The list of the distinct triples of the groups `j < N` (Lemma 6.5(c)). -/
noncomputable def tripList (W : List E) (k ℓ N : ℕ) : List (ℚ × ℚ × ℚ) :=
  (((range N).image fun j => shape W k ℓ (gt W k ℓ j)).image (G.tripleOf b)).toList

/-- The `τ`-th triple of the list, `(0, 0, 0)` beyond its end. -/
noncomputable def tripAt (W : List E) (k ℓ N τ : ℕ) : ℚ × ℚ × ℚ :=
  (G.tripList b W k ℓ N).getD τ (0, 0, 0)

/-- The label `τ(j)` carrying the triple of group `j`. -/
noncomputable def tauOf (W : List E) (k ℓ N j : ℕ) : ℕ :=
  (G.tripList b W k ℓ N).idxOf (G.tripleOf b (shape W k ℓ (gt W k ℓ j)))

/-- `δ = den(x_0) ∏_{τ < P} den(Q^in_τ) den(Q^out_τ)` (Proposition 8.2). -/
noncomputable def delta (W : List E) (x : ℕ → ℚ) (k ℓ N P : ℕ) : ℕ :=
  (x 0).den * ∏ τ ∈ range P, ((G.tripAt b W k ℓ N τ).2.1.den * (G.tripAt b W k ℓ N τ).2.2.den)

/-- The coordinates `Y_0 = δ (x_0 - g(W_*))`, `Y_{2τ+1} = δ R_τ`, `Y_{2τ+2} = δ Q^out_τ`. -/
noncomputable def coord (W : List E) (x : ℕ → ℚ) (k ℓ N P ι : ℕ) : ℚ :=
  if ι = 0 then (G.delta b W x k ℓ N P : ℚ) * (x 0 - G.branchConst b (W.take (gt W k ℓ 0)))
  else if ι % 2 = 1 then (G.delta b W x k ℓ N P : ℚ) * (G.tripAt b W k ℓ N ((ι - 1) / 2)).1
  else (G.delta b W x k ℓ N P : ℚ) * (G.tripAt b W k ℓ N ((ι - 2) / 2)).2.2

variable {G b} {wv : V} {B B₁ η : ℝ} {h β β' L D : ℕ} {W : List E}
  {x : ℕ → ℚ} {n k ℓ : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

/-- Lemma 6.4 at one scale: if `c_j k + k < T` for all `j ≤ N`, then `t_j ≤ c_j k` and
`t_j < T - k` for all `j ≤ N`. -/
theorem ScaleOK.gt_good (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) {N : ℕ}
    (hN : ∀ j ≤ N, bnd (runA1 cg (∑ p ∈ S, lam p) h) (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L j
      * k + k < W.length) :
    ∀ j ≤ N, (gt W k ℓ j : ℝ) ≤ bnd (runA1 cg (∑ p ∈ S, lam p) h)
        (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L j * k ∧ gt W k ℓ j < W.length - k := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hb := hs.gt_le_bnd hg hB hB₁ j fun j' hj' => (ih j' hj' (by omega)).2
    refine ⟨hb, ?_⟩
    have := hN j hj
    have : (gt W k ℓ j : ℝ) + k < W.length := by linarith
    have : gt W k ℓ j + k < W.length := by exact_mod_cast this
    omega

/-- Lemma 6.5(c) for the list: at most `P = (β' + 1)^{β + 1} β` distinct triples, provided the
groups `j < N` start before `T - k`. -/
theorem ScaleOK.length_tripList (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {N : ℕ}
    (hN : ∀ j < N, gt W k ℓ j < W.length - k) :
    (G.tripList b W k ℓ N).length ≤ (β' + 1) ^ (β + 1) * β := by
  rw [tripList, length_toList]
  refine le_trans card_image_le ?_
  rw [show ((range N).image fun j => shape W k ℓ (gt W k ℓ j)) =
    ((range N).image (gt W k ℓ)).image (shape W k ℓ) by rw [image_image]; rfl]
  refine card_image_shape_le hs.one_le_k hs.k_lt.le hs.marks_le hs.trMarks_le hs.two_βℓ _ ?_
  intro t ht
  obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
  exact ⟨gt_marked j, hN j (mem_range.1 hj)⟩

/-- The label of a group carries its triple. -/
theorem tripAt_tauOf {N j : ℕ} (hj : j < N) :
    G.tauOf b W k ℓ N j < (G.tripList b W k ℓ N).length ∧
      G.tripAt b W k ℓ N (G.tauOf b W k ℓ N j) = G.tripleOf b (shape W k ℓ (gt W k ℓ j)) := by
  have hmem : G.tripleOf b (shape W k ℓ (gt W k ℓ j)) ∈ G.tripList b W k ℓ N := by
    rw [tripList, mem_toList]
    exact mem_image.2 ⟨_, mem_image.2 ⟨j, mem_range.2 hj, rfl⟩, rfl⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  refine ⟨hlt, ?_⟩
  rw [tripAt, tauOf, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

/-- Every entry of the list is the triple of some group `j < N`, or `(0, 0, 0)`. -/
theorem tripAt_cases {N : ℕ} (τ : ℕ) :
    G.tripAt b W k ℓ N τ = (0, 0, 0) ∨
      ∃ j < N, G.tripAt b W k ℓ N τ = G.tripleOf b (shape W k ℓ (gt W k ℓ j)) := by
  by_cases hτ : τ < (G.tripList b W k ℓ N).length
  · right
    have hmem : (G.tripList b W k ℓ N)[τ] ∈ G.tripList b W k ℓ N := List.getElem_mem hτ
    have hmem2 : (G.tripList b W k ℓ N)[τ] ∈
        ((range N).image fun j => shape W k ℓ (gt W k ℓ j)).image (G.tripleOf b) :=
      mem_toList.1 hmem
    obtain ⟨sh, hsh, he⟩ := mem_image.1 hmem2
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hsh
    refine ⟨j, mem_range.1 hj, ?_⟩
    rw [tripAt, List.getD_eq_getElem _ _ hτ]
    exact he.symm
  · left
    exact List.getD_eq_default _ _ (not_lt.1 hτ)

/-- (S1) at one scale, by induction on the number of groups using Lemma 6.5(a):
`Y_0 - ∑_{j<N'} M_j δ R_j + ∑_{j<N'} M_{j+1} δ Q^out_j = M_{N'} δ x_{t_{N'}}` for `N' ≤ N`. -/
theorem ScaleOK.S1_at (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {N : ℕ} (hN : ∀ j < N, gt W k ℓ j < W.length - k)
    (d : ℚ) : ∀ N' ≤ N,
    d * (x 0 - G.branchConst b (W.take (gt W k ℓ 0))) -
        ∑ j ∈ range N', G.invSlope (W.take (gt W k ℓ j)) *
          (d * (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).1) +
        ∑ j ∈ range N', G.invSlope (W.take (gt W k ℓ (j + 1))) *
          (d * (G.tripleOf b (shape W k ℓ (gt W k ℓ j))).2.2) =
      G.invSlope (W.take (gt W k ℓ N')) * (d * x (gt W k ℓ N')) := by
  intro N' hN'
  induction N' with
  | zero =>
    simp only [range_zero, sum_empty, sub_zero, add_zero]
    have hle : gt W k ℓ 0 ≤ W.length := by
      have := runEnd_le (w := W) (k := k) (ℓ := ℓ) (first_spec.1).1; simp only [gt]; omega
    have hx := hs.states.eq_branch (gt W k ℓ 0) 0 (by omega)
    simp only [List.drop_zero, Nat.zero_add, branch] at hx
    rw [hx]; ring
  | succ N' ih =>
    rw [sum_range_succ, sum_range_succ]
    have ih' := ih (by omega)
    have ht := hN N' (by omega)
    have hid := hs.group_identity hg ht
    have hle : gt W k ℓ N' ≤ gt W k ℓ (N' + 1) :=
      le_trans (le_nxt _) (nxt_le_gt_succ (w := W) (k := k) (ℓ := ℓ) N')
    have hM := invSlope_take_add (G := G) (W := W) hle
    have hgs : gt W k ℓ (N' + 1) = runEnd W k ℓ (nxt W k (gt W k ℓ N')) := rfl
    rw [← hgs] at hid
    have e : G.invSlope (W.take (gt W k ℓ N')) * (d * x (gt W k ℓ N')) -
        G.invSlope (W.take (gt W k ℓ N')) * (d * (G.tripleOf b (shape W k ℓ (gt W k ℓ N'))).1) +
        G.invSlope (W.take (gt W k ℓ (N' + 1))) *
          (d * (G.tripleOf b (shape W k ℓ (gt W k ℓ N'))).2.2) =
        G.invSlope (W.take (gt W k ℓ (N' + 1))) * (d * x (gt W k ℓ (N' + 1))) := by
      rw [hM]
      conv_lhs => rw [hid]
      ring
    rw [← e, ← ih']
    ring

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
