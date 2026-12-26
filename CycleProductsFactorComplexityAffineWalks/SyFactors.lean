/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The graph of factors of order `k` (Section 5.1)

For a word `w` of length `T` and an order `1 ≤ k < T`: positions `0 ≤ r ≤ T - k`, the node
`w[r, r + k)` at position `r`, transitions (factors of length `k + 1`), the out-degree of a
node, special nodes, the final node, marks and marked positions, and the next marked position
`nxt r` after a position `r < T - k`. The main facts:

* the determinism behind Lemma 5.3(a): a node that is not special and occurs at a position
  before `T - k` has exactly one transition;
* Lemma 5.3(b): the nodes strictly between two consecutive marked positions are pairwise
  distinct and unmarked, so consecutive marked positions differ by at most `p_w(k)`;
* Lemma 5.3(c): the word between a marked position and the next one, and the next mark,
  depend only on the transition at the marked position (`arc_det`);
* Lemma 5.1 and Lemma 5.2, with the choice of `k` (`exists_order`).

The arcs of the written proof are not introduced as objects: Lemma 5.3(c) is used directly in
the form "equal transitions give equal words and equal next marks".
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe v

open Finset

namespace FG

variable {E : Type v} [DecidableEq E]

/-- The set `F_n(w)` of factors of length `n` of `w`; its cardinality is `p_w(n)`. -/
def facs (w : List E) (n : ℕ) : Finset (List E) :=
  (range (w.length + 1 - n)).image fun i => (w.drop i).take n

/-- `factorCount` is the cardinality of the set of factors. -/
theorem factorCount_eq_card (w : List E) (n : ℕ) : factorCount w n = (facs w n).card := rfl

/-- The node `v(r) = w[r, r + k)` at position `r`. -/
def node (w : List E) (k r : ℕ) : List E := (w.drop r).take k

/-- The transition `w[r, r + k + 1)` at position `r < T - k`. -/
def trans (w : List E) (k r : ℕ) : List E := (w.drop r).take (k + 1)

/-- The out-degree of a node `v`: the number of transitions (factors of length `k + 1`) with
prefix `v`. -/
def outdeg (w : List E) (k : ℕ) (v : List E) : ℕ :=
  ((facs w (k + 1)).filter fun u => u.take k = v).card

/-- A node is special if it has at least two transitions. -/
def IsSpecial (w : List E) (k : ℕ) (v : List E) : Prop := 2 ≤ outdeg w k v

/-- The final node `v(T - k)`. -/
def final (w : List E) (k : ℕ) : List E := node w k (w.length - k)

/-- A mark: a special node or the final node. -/
def IsMark (w : List E) (k : ℕ) (v : List E) : Prop := IsSpecial w k v ∨ v = final w k

/-- Marks are decidable, so that they can be counted. -/
instance decIsMark (w : List E) (k : ℕ) : DecidablePred (IsMark w k) :=
  fun v => inferInstanceAs (Decidable (2 ≤ outdeg w k v ∨ v = final w k))

/-- The set of marks (Lemma 5.2(b) bounds its size). -/
def marks (w : List E) (k : ℕ) : Finset (List E) := (facs w k).filter (IsMark w k)

/-- The set of transitions leading from marks (Lemma 5.2(b) bounds its size). -/
def trMarks (w : List E) (k : ℕ) : Finset (List E) :=
  (facs w (k + 1)).filter fun u => IsMark w k (u.take k)

/-- A marked position: a position whose node is a mark. -/
def IsMarked (w : List E) (k r : ℕ) : Prop := r ≤ w.length - k ∧ IsMark w k (node w k r)

/-- Marked positions are decidable, so that `Nat.find` can locate them. -/
instance decIsMarked (w : List E) (k : ℕ) : DecidablePred (IsMarked w k) :=
  fun r => inferInstanceAs (Decidable (r ≤ w.length - k ∧ IsMark w k (node w k r)))

/-- The last position `T - k` is marked, since it carries the final node. -/
theorem isMarked_last (w : List E) (k : ℕ) : IsMarked w k (w.length - k) := ⟨le_rfl, Or.inr rfl⟩

/-- The next marked position after a position `r < T - k` (it exists since `T - k` is marked);
positions `r ≥ T - k` are left in place. -/
def nxt (w : List E) (k r : ℕ) : ℕ :=
  if h : r < w.length - k then
    Nat.find (⟨w.length - k, h, isMarked_last w k⟩ : ∃ r', r < r' ∧ IsMarked w k r')
  else r

/-- The first marked position `r_0`. -/
def first (w : List E) (k : ℕ) : ℕ :=
  Nat.find (⟨w.length - k, isMarked_last w k⟩ : ∃ r, IsMarked w k r)

variable {w : List E} {k : ℕ}

/-! ### Basic facts on factors, nodes and transitions -/

/-- Membership in `F_n(w)`. -/
theorem mem_facs {n : ℕ} {u : List E} :
    u ∈ facs w n ↔ ∃ i, i + n ≤ w.length ∧ (w.drop i).take n = u := by
  simp only [facs, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩

/-- The node at a position is a factor of length `k`. -/
theorem node_mem_facs {r : ℕ} (h : r + k ≤ w.length) : node w k r ∈ facs w k :=
  mem_facs.2 ⟨r, h, rfl⟩

/-- The transition at a position `r < T - k` is a factor of length `k + 1`. -/
theorem trans_mem_facs {r : ℕ} (h : r + k + 1 ≤ w.length) : trans w k r ∈ facs w (k + 1) :=
  mem_facs.2 ⟨r, by omega, rfl⟩

omit [DecidableEq E] in
/-- The transition at `r` leads from the node at `r`. -/
theorem trans_take (r : ℕ) : (trans w k r).take k = node w k r := by
  simp [trans, node, List.take_take]

omit [DecidableEq E] in
/-- The transition at `r` leads to the node at `r + 1`. -/
theorem node_succ (r : ℕ) : node w k (r + 1) = (trans w k r).drop 1 := by
  simp [trans, node, List.drop_take, List.drop_drop]

omit [DecidableEq E] in
/-- The letters of a node are letters of the word. -/
theorem node_getElem? {r d : ℕ} (hd : d < k) : (node w k r)[d]? = w[r + d]? := by
  simp [node, hd]

/-- Lemma 5.3(a), determinism: at two positions `< T - k` carrying the same node, if that node
is not special, the next nodes agree (the node has only one transition). -/
theorem node_succ_eq {r r' : ℕ} (hr : r + k < w.length) (hr' : r' + k < w.length)
    (h : node w k r = node w k r') (hs : ¬ IsSpecial w k (node w k r)) :
    node w k (r + 1) = node w k (r' + 1) := by
  have hle : outdeg w k (node w k r) ≤ 1 := by unfold IsSpecial at hs; omega
  have h1 : trans w k r ∈ (facs w (k + 1)).filter fun u => u.take k = node w k r :=
    mem_filter.2 ⟨trans_mem_facs (by omega), trans_take r⟩
  have h2 : trans w k r' ∈ (facs w (k + 1)).filter fun u => u.take k = node w k r :=
    mem_filter.2 ⟨trans_mem_facs (by omega), (trans_take r').trans h.symm⟩
  rw [node_succ, node_succ, card_le_one.1 hle _ h1 _ h2]

/-- Markedness of a position depends only on its node. -/
theorem isMarked_iff_of_node_eq {r r' : ℕ} (hr : r ≤ w.length - k) (hr' : r' ≤ w.length - k)
    (h : node w k r = node w k r') : IsMarked w k r ↔ IsMarked w k r' := by
  simp only [IsMarked, hr, hr', true_and, h]

/-- An unmarked position `≤ T - k` is `< T - k`. -/
theorem lt_of_not_isMarked {r : ℕ} (hr : r ≤ w.length - k) (h : ¬ IsMarked w k r) :
    r < w.length - k := by
  rcases lt_or_eq_of_le hr with h' | h'
  · exact h'
  · exact absurd (h' ▸ isMarked_last w k) h

/-! ### The next marked position -/

/-- `nxt r` is a marked position after `r`, with no marked position strictly between. -/
theorem nxt_spec {r : ℕ} (h : r < w.length - k) :
    r < nxt w k r ∧ IsMarked w k (nxt w k r) ∧
      ∀ z, r < z → z < nxt w k r → ¬ IsMarked w k z := by
  have H : ∃ r', r < r' ∧ IsMarked w k r' := ⟨w.length - k, h, isMarked_last w k⟩
  have e : nxt w k r = Nat.find H := by simp [nxt, h]
  rw [e]
  refine ⟨(Nat.find_spec H).1, (Nat.find_spec H).2, fun z hz hzn hm => ?_⟩
  exact absurd (Nat.find_min' H ⟨hz, hm⟩) (not_le.2 hzn)

/-- `nxt` leaves positions `≥ T - k` in place. -/
theorem nxt_of_le {r : ℕ} (h : w.length - k ≤ r) : nxt w k r = r := by
  simp [nxt, not_lt.2 h]

/-- `nxt` never moves backwards. -/
theorem le_nxt (r : ℕ) : r ≤ nxt w k r := by
  by_cases h : r < w.length - k
  · exact (nxt_spec h).1.le
  · rw [nxt_of_le (not_lt.1 h)]

/-- `nxt` stays inside the positions. -/
theorem nxt_le {r : ℕ} (h : r ≤ w.length - k) : nxt w k r ≤ w.length - k := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact (nxt_spec h').2.1.1
  · rw [nxt_of_le h'.ge, h']

/-- The characterization of `nxt r`: the first marked position after `r`. -/
theorem nxt_eq_of {r y : ℕ} (hr : r < w.length - k) (hy : r < y) (hm : IsMarked w k y)
    (hb : ∀ z, r < z → z < y → ¬ IsMarked w k z) : nxt w k r = y := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hr
  rcases lt_trichotomy (nxt w k r) y with h | h | h
  · exact absurd h2 (hb _ h1 h)
  · exact h
  · exact absurd hm (h3 y hy h)

/-- The first marked position is marked and every earlier position is unmarked. -/
theorem first_spec : IsMarked w k (first w k) ∧ ∀ z, z < first w k → ¬ IsMarked w k z := by
  have H : ∃ r, IsMarked w k r := ⟨w.length - k, isMarked_last w k⟩
  refine ⟨Nat.find_spec H, fun z hz hm => ?_⟩
  exact absurd (Nat.find_min' H hm) (not_le.2 hz)

/-! ### Lemma 5.3(b): unmarked stretches are short -/

/-- Lemma 5.3(b), the claim of its proof: along a stretch of unmarked positions, no node
repeats (otherwise the unique transitions would loop forever inside the stretch). -/
theorem node_ne_of_unmarked (hk : 1 ≤ k) {a b : ℕ}
    (hblk : ∀ x, a ≤ x → x < b → x ≤ w.length - k ∧ ¬ IsMarked w k x) :
    ∀ x x', a ≤ x → x < x' → x' < b → node w k x ≠ node w k x' := by
  intro x x' hx hxx' hx' heq
  have claim : ∀ d, ∃ y, x ≤ y ∧ y < x' ∧ node w k (x + d) = node w k y ∧
      x + d ≤ w.length - k := by
    intro d
    induction d with
    | zero => exact ⟨x, le_rfl, hxx', rfl, (hblk x hx (by omega)).1⟩
    | succ d ih =>
      obtain ⟨y, hy1, hy2, hyn, hd⟩ := ih
      have hyb := hblk y (by omega) (by omega)
      have hyT : y < w.length - k := lt_of_not_isMarked hyb.1 hyb.2
      have hnm : ¬ IsMark w k (node w k y) := fun hm => hyb.2 ⟨hyb.1, hm⟩
      have hdT : x + d < w.length - k := by
        rcases lt_or_eq_of_le hd with h | h
        · exact h
        · exfalso
          apply hnm
          rw [← hyn, h]
          exact Or.inr rfl
      have hs := node_succ_eq (w := w) (k := k) (r := x + d) (r' := y) (by omega) (by omega) hyn
        (fun hs => hnm (Or.inl (hyn ▸ hs)))
      by_cases hy' : y + 1 < x'
      · exact ⟨y + 1, by omega, hy', hs, by omega⟩
      · have hyx : y + 1 = x' := by omega
        refine ⟨x, le_rfl, hxx', ?_, by omega⟩
        rw [show x + (d + 1) = x + d + 1 by ring, hs, hyx, heq]
  obtain ⟨_, _, _, _, h⟩ := claim (w.length + 1)
  omega

/-- Lemma 5.3(b), the count: a stretch `[a, b)` of unmarked positions has at most
`p_w(k) - 1` elements (its nodes are distinct and differ from the final node). -/
theorem unmarked_card (hk : 1 ≤ k) (hkT : k ≤ w.length) {a b : ℕ}
    (hblk : ∀ x, a ≤ x → x < b → x ≤ w.length - k ∧ ¬ IsMarked w k x) :
    b - a + 1 ≤ (facs w k).card := by
  have hfin : final w k ∈ facs w k := node_mem_facs (by omega)
  have hmaps :
      Set.MapsTo (fun d => node w k (a + d)) (range (b - a)) ((facs w k).erase (final w k)) := by
    intro d hd
    simp only [coe_range, Set.mem_Iio] at hd
    have hb := hblk (a + d) (by omega) (by omega)
    refine mem_erase.2 ⟨fun he => hb.2 ⟨hb.1, Or.inr he⟩, node_mem_facs (by omega)⟩
  have hinj : Set.InjOn (fun d => node w k (a + d)) (range (b - a)) := by
    intro d hd d' hd' he
    simp only [coe_range, Set.mem_Iio] at hd hd'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact node_ne_of_unmarked hk hblk (a + d) (a + d') (by omega) (by omega) (by omega) he
    · exact node_ne_of_unmarked hk hblk (a + d') (a + d) (by omega) (by omega) (by omega) he.symm
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range, card_erase_of_mem hfin] at this
  have : 0 < (facs w k).card := card_pos.2 ⟨_, hfin⟩
  omega

/-- Lemma 5.3(b): consecutive marked positions differ by at most `p_w(k)`. -/
theorem nxt_sub_le (hk : 1 ≤ k) (hkT : k ≤ w.length) {r : ℕ} (hr : r < w.length - k) :
    nxt w k r - r ≤ (facs w k).card := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hr
  have := unmarked_card hk hkT (a := r + 1) (b := nxt w k r) fun x hx hxb =>
    ⟨le_trans hxb.le h2.1, h3 x (by omega) hxb⟩
  omega

/-- Lemma 5.3(b): the first marked position is less than `p_w(k)`. -/
theorem first_lt (hk : 1 ≤ k) (hkT : k ≤ w.length) : first w k < (facs w k).card := by
  have hf := first_spec (w := w) (k := k)
  have := unmarked_card hk hkT (a := 0) (b := first w k) fun x _ hxb =>
    ⟨le_trans hxb.le hf.1.1, hf.2 x hxb⟩
  omega

/-! ### Lemma 5.3(c): arcs -/

/-- Lemma 5.3(c): two positions `< T - k` with the same transition have their next marked
positions at the same distance, the same word up to them, and the same next mark. -/
theorem arc_det (hk : 1 ≤ k) {r r' : ℕ} (hr : r < w.length - k) (hr' : r' < w.length - k)
    (htr : trans w k r = trans w k r') :
    nxt w k r - r = nxt w k r' - r' ∧ node w k (nxt w k r) = node w k (nxt w k r') ∧
      (w.drop r).take (nxt w k r - r) = (w.drop r').take (nxt w k r' - r') := by
  obtain ⟨h1, h2, h3⟩ := nxt_spec hr
  set D := nxt w k r - r with hD
  have claim : ∀ d, d ≤ D → r' + d ≤ w.length - k ∧ node w k (r + d) = node w k (r' + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by omega, ?_⟩
      simp only [Nat.add_zero]
      rw [← trans_take, htr, trans_take]
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0
        refine ⟨by omega, ?_⟩
        simp only [Nat.zero_add]
        rw [node_succ, node_succ, htr]
      · have hum : ¬ IsMarked w k (r + d) := h3 _ (by omega) (by omega)
        have hle : r + d ≤ w.length - k := by have := h2.1; omega
        have hlt : r + d < w.length - k := lt_of_not_isMarked hle hum
        have hum' : ¬ IsMarked w k (r' + d) := fun hm =>
          hum ((isMarked_iff_of_node_eq hle ih1 ih2).2 hm)
        have hlt' : r' + d < w.length - k := lt_of_not_isMarked ih1 hum'
        refine ⟨by omega, ?_⟩
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact node_succ_eq (by omega) (by omega) ih2 fun hs => hum ⟨hle, Or.inl hs⟩
  have hD1 : 0 < D := by omega
  obtain ⟨c1, c2⟩ := claim D le_rfl
  have hnr : r + D = nxt w k r := by omega
  have hn' : nxt w k r' = r' + D := by
    refine nxt_eq_of hr' (by omega) ?_ ?_
    · exact (isMarked_iff_of_node_eq (by rw [hnr]; exact h2.1) c1 c2).1 (hnr ▸ h2)
    · intro z hz hzD hm
      obtain ⟨e1, e2⟩ := claim (z - r') (by omega)
      have hz' : r' + (z - r') = z := by omega
      rw [hz'] at e1 e2
      have hle : r + (z - r') ≤ w.length - k := by have := h2.1; omega
      exact h3 (r + (z - r')) (by omega) (by omega)
        ((isMarked_iff_of_node_eq hle e1 e2).2 hm)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hn', ← c2, hnr]
  · rw [hn', show r' + D - r' = D by omega]
    apply List.ext_getElem?
    intro d
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hd
    · have := congrArg (fun l : List E => l[0]?) (claim d hd.le).2
      simp only [node_getElem? (show 0 < k by omega), Nat.add_zero] at this
      exact this
    · rfl

/-! ### Lemmas 5.1 and 5.2 -/

/-- Lemma 5.1: `p_w(j) ≤ p_w(n) + n - j` for `j ≤ n ≤ T`. -/
theorem card_facs_le {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ w.length) :
    (facs w j).card ≤ (facs w n).card + (n - j) := by
  have hsub : facs w j ⊆ (facs w n).image (List.take j) ∪
      (Ico (w.length + 1 - n) (w.length + 1 - j)).image (fun i => (w.drop i).take j) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_facs.1 hu
    rcases lt_or_ge i (w.length + 1 - n) with h | h
    · refine mem_union_left _ (mem_image.2 ⟨(w.drop i).take n, mem_facs.2 ⟨i, by omega, rfl⟩, ?_⟩)
      rw [List.take_take, min_eq_left hjn]
    · exact mem_union_right _ (mem_image.2 ⟨i, mem_Ico.2 ⟨h, by omega⟩, rfl⟩)
  calc (facs w j).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (facs w n).card + (Ico (w.length + 1 - n) (w.length + 1 - j)).card :=
        add_le_add card_image_le card_image_le
    _ = _ := by rw [Nat.card_Ico]; omega

/-- Every transition leads from a factor of length `k`. -/
theorem take_mem_facs {u : List E} (hu : u ∈ facs w (k + 1)) : u.take k ∈ facs w k := by
  obtain ⟨i, hi, rfl⟩ := mem_facs.1 hu
  rw [List.take_take, min_eq_left (Nat.le_succ k)]
  exact node_mem_facs (by omega)

/-- Lemma 5.2(a): each transition leads from one node, so the out-degrees add up to
`p_w(k + 1)`. -/
theorem sum_outdeg : ∑ v ∈ facs w k, outdeg w k v = (facs w (k + 1)).card :=
  (card_eq_sum_card_fiberwise fun _ hu => take_mem_facs hu).symm

/-- Lemma 5.2(a): every node other than the final one has a transition. -/
theorem one_le_outdeg {v : List E} (hv : v ∈ facs w k) (hne : v ≠ final w k) :
    1 ≤ outdeg w k v := by
  obtain ⟨i, hi, rfl⟩ := mem_facs.1 hv
  have hik : i ≠ w.length - k := fun h => hne (by rw [h]; rfl)
  refine card_pos.2 ⟨trans w k i, mem_filter.2 ⟨trans_mem_facs (by omega), trans_take i⟩⟩

/-- The sum `σ(k) = ∑_v (out(v) - 1)^+` of Lemma 5.2. -/
def sig (w : List E) (k : ℕ) : ℕ := ∑ v ∈ facs w k, (outdeg w k v - 1)

/-- Lemma 5.2(a): `σ(k) + p_w(k) ≤ p_w(k + 1) + 1`. -/
theorem sig_add_card_le : sig w k + (facs w k).card ≤ (facs w (k + 1)).card + 1 := by
  have h1 : sig w k + (facs w k).card =
      ∑ v ∈ facs w k, (outdeg w k v - 1 + 1) := by
    rw [sig, sum_add_distrib, card_eq_sum_ones]
  have h2 : ∑ v ∈ facs w k, (outdeg w k v - 1 + 1) ≤
      ∑ v ∈ facs w k, (outdeg w k v + if v = final w k then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    by_cases hf : v = final w k
    · simp only [hf, ↓reduceIte]; omega
    · have := one_le_outdeg hv hf
      simp only [hf, ↓reduceIte]; omega
  have h3 : ∑ v ∈ facs w k, (outdeg w k v + if v = final w k then 1 else 0) =
      (facs w (k + 1)).card + (if final w k ∈ facs w k then 1 else 0) := by
    rw [sum_add_distrib, sum_outdeg, sum_ite_eq']
  have h4 : (if final w k ∈ facs w k then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Lemma 5.2(b): there are at most `σ(k) + 1` marks. -/
theorem card_marks_le : (marks w k).card ≤ sig w k + 1 := by
  have h1 : (marks w k).card ≤
      ∑ v ∈ marks w k, ((outdeg w k v - 1) + if v = final w k then 1 else 0) := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun v hv => ?_
    rcases (mem_filter.1 hv).2 with hs | hf
    · unfold IsSpecial at hs; omega
    · simp [hf]
  rw [sum_add_distrib, sum_ite_eq'] at h1
  have h2 : ∑ v ∈ marks w k, (outdeg w k v - 1) ≤ sig w k :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 : (if final w k ∈ marks w k then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Lemma 5.2(b): there are at most `2σ(k) + 1` transitions leading from marks. -/
theorem card_trMarks_le : (trMarks w k).card ≤ 2 * sig w k + 1 := by
  have hfib : (trMarks w k).card = ∑ v ∈ marks w k, outdeg w k v := by
    rw [card_eq_sum_card_fiberwise (f := List.take k) (t := marks w k)]
    · refine sum_congr rfl fun v hv => ?_
      unfold outdeg trMarks
      rw [filter_filter]
      congr 1
      refine filter_congr fun u _ => ?_
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (mem_filter.1 hv).2, h⟩
    · intro u hu
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨take_mem_facs hu1, hu2⟩
  have h1 : ∑ v ∈ marks w k, outdeg w k v ≤
      ∑ v ∈ marks w k, (2 * (outdeg w k v - 1) + if v = final w k then 1 else 0) := by
    refine sum_le_sum fun v hv => ?_
    by_cases hs : IsSpecial w k v
    · unfold IsSpecial at hs; split_ifs <;> omega
    · have hf : v = final w k := ((mem_filter.1 hv).2).resolve_left hs
      unfold IsSpecial at hs
      simp only [hf, ↓reduceIte]
      omega
  rw [sum_add_distrib, ← mul_sum, sum_ite_eq'] at h1
  have h2 : ∑ v ∈ marks w k, (outdeg w k v - 1) ≤ sig w k :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 : (if final w k ∈ marks w k then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- The telescoping sum in the proof of Lemma 5.2(b). -/
theorem sum_sig_le (a : ℕ) : ∀ m, a + m ≤ w.length →
    ∑ d ∈ range m, sig w (a + d) + (facs w a).card ≤ (facs w (a + m)).card + m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := sum_sig_le a m (by omega)
    have hs := sig_add_card_le (w := w) (k := a + m)
    rw [sum_range_succ, show a + (m + 1) = a + m + 1 by ring]
    omega

/-- Lemma 5.2(b), the choice of the order: if `2 ≤ n < T` and `p_w(n) ≤ A n`, there is `k`
with `n / 2 ≤ k ≤ n - 1` such that there are at most `3A + 2` marks, at most `6A + 3`
transitions leading from marks, and `p_w(k) ≤ 2(A + 1) k`. -/
theorem exists_order {n : ℕ} (hn : 2 ≤ n) (hnT : n < w.length) {A : ℝ} (hA : 0 ≤ A)
    (hp : (factorCount w n : ℝ) ≤ A * n) :
    ∃ k, 1 ≤ k ∧ k < n ∧ n ≤ 2 * k ∧ ((marks w k).card : ℝ) ≤ 3 * A + 2 ∧
      ((trMarks w k).card : ℝ) ≤ 6 * A + 3 ∧ ((facs w k).card : ℝ) ≤ 2 * (A + 1) * k := by
  set m := n / 2 with hm
  set a := n - m with ha
  have hm1 : 1 ≤ m := by omega
  have h3m : n ≤ 3 * m := by omega
  have htel := sum_sig_le (w := w) a m (by omega)
  rw [show a + m = n by omega] at htel
  have hpn : ((facs w n).card : ℝ) ≤ A * n := hp
  have hex : ∃ d ∈ range m, (sig w (a + d) : ℝ) ≤ 3 * A + 1 := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ d ∈ range m, (3 * A + 1) < ∑ d ∈ range m, (sig w (a + d) : ℝ) :=
      sum_lt_sum_of_nonempty ⟨0, mem_range.2 (by omega)⟩ hcon
    rw [sum_const, card_range, nsmul_eq_mul] at hlt
    have htel' : (∑ d ∈ range m, (sig w (a + d) : ℝ)) ≤ (facs w n).card + m := by
      have : (∑ d ∈ range m, sig w (a + d) : ℕ) ≤ (facs w n).card + m := by omega
      exact_mod_cast this
    have : (n : ℝ) ≤ 3 * m := by exact_mod_cast h3m
    nlinarith
  obtain ⟨d, hd, hsig⟩ := hex
  rw [mem_range] at hd
  refine ⟨a + d, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have := card_marks_le (w := w) (k := a + d)
    have : ((marks w (a + d)).card : ℝ) ≤ sig w (a + d) + 1 := by exact_mod_cast this
    linarith
  · have := card_trMarks_le (w := w) (k := a + d)
    have : ((trMarks w (a + d)).card : ℝ) ≤ 2 * sig w (a + d) + 1 := by exact_mod_cast this
    linarith
  · have h1 := card_facs_le (w := w) (j := a + d) (n := n) (by omega) hnT.le
    have h1' : ((facs w (a + d)).card : ℝ) ≤ (facs w n).card + n := by
      have : (facs w (a + d)).card ≤ (facs w n).card + n := by omega
      exact_mod_cast this
    have h2 : (n : ℝ) ≤ 2 * ((a + d : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (a + d) by omega)
    nlinarith

end FG

end CycleProductsFactorComplexityAffineWalks
