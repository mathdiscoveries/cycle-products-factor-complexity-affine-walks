/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyRuns
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# The shape of a group and the bounded list (Lemma 6.5(c), combinatorial part)

A group starts at a position `t < T - k` carrying a long arc; it consists of that arc and the
run of short arcs from `nxt t`. Its *shape* is the quadruple `(case, U, Z, Z°)` of words of
Section 6.5: in case (2) of Lemma 5.5, `U = w[t, ρ_{y₁})`, `Z = w[ρ_{y₁}, ρ_{y₁} + π)` and
`Z° = w[ρ_q, ρ_q + π)`; in case (1), `U = w[t, ρ_q)` and `Z`, `Z°` are empty. The triple
`(R_j, Q^in_j, Q^out_j)` of the group is a function of its shape.

Lemma 6.5(c) is proved in the form `card_image_shape_le`: for `1 ≤ k ≤ T`, `β ≥ #marks`,
`β' ≥ #transitions from marks` and `2βℓ ≤ k`, at most `(β' + 1)^{β + 1} β` shapes occur over any
set of group starts (marked positions before `T - k`). Under the same conditions on `k`, `β` and
`ℓ` the shape is determined by the data `(κ_ν, κ_{ν+1}, …, κ_{ν+c}; μ_q)` of the written proof,
encoded as the list of transitions at `t, ρ_0, …, ρ_{c-1}` padded with `none` to length
`β + 1`, together with the end mark (`shape_det`).

The file also contains the choice of the threshold between short and long arcs
(`exists_short_long`), which replaces the passage to a subsequence in Lemma 5.4.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe v

open Finset

/-- Bounding the image of a map that factors through another one: if `f a = f b` whenever
`g a = g b`, then `f` takes at most as many values on `s` as `g`. -/
theorem card_image_le_of_factor {ι α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset ι}
    {f : ι → α} {g : ι → β} (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  have h1 : (s.image f).card ≤ (s.image fun a => (g a, f a)).card := by
    have : s.image f = (s.image fun a => (g a, f a)).image Prod.snd := by
      rw [image_image]; rfl
    rw [this]
    exact card_image_le
  refine le_trans h1 (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    exact mem_image.2 ⟨a, ha, rfl⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    simp only at hxy
    simp [hxy, h a ha b hb hxy]

namespace FG

variable {E : Type v} [DecidableEq E] {w : List E} {k ℓ : ℕ}

/-! ### More on runs -/

/-- `c ≤ q`. -/
theorem runC_le_runLen (ρ0 : ℕ) : runC w k ℓ ρ0 ≤ runLen w k ℓ ρ0 := by
  unfold runC
  split_ifs with h
  · exact (runY_spec h).1
  · exact le_rfl

/-- `c ≤ β`: in case (1) `q + 1 ≤ #marks`, in case (2) `y₂ ≤ #marks`. -/
theorem runC_le {ρ0 β : ℕ} (h : IsMarked w k ρ0) (hkT : k ≤ w.length)
    (hβ : (marks w k).card ≤ β) : runC w k ℓ ρ0 ≤ β := by
  unfold runC
  split_ifs with hr
  · exact le_trans (runY2_le h hkT hr) hβ
  · have := run_noRep h hkT hr; omega

/-- Case (2) is detected by the marks up to `μ_c`: it holds iff `μ_c` repeats an earlier
mark. -/
theorem rep_iff (ρ0 : ℕ) : Rep w k ℓ ρ0 ↔
    ∃ y', y' < runC w k ℓ ρ0 ∧
      node w k (rho w k ρ0 y') = node w k (rho w k ρ0 (runC w k ℓ ρ0)) := by
  constructor
  · intro hr
    obtain ⟨-, h12, he, -, -⟩ := runY_spec hr
    have : runC w k ℓ ρ0 = runY2 w k ℓ ρ0 := by simp [runC, hr]
    rw [this]
    exact ⟨_, h12, he⟩
  · intro ⟨y', hy', he⟩
    by_contra hr
    have : runC w k ℓ ρ0 = runLen w k ℓ ρ0 := by simp [runC, hr]
    rw [this] at hy' he
    exact hr ⟨_, le_rfl, y', hy', he⟩

/-- The points `nxt^y(t)` with `y ≤ c` lie before `T - k` (for a group start `t < T - k`). -/
theorem iter_lt {t : ℕ} (ht : t < w.length - k) {y : ℕ} (hy : y ≤ runC w k ℓ (nxt w k t)) :
    (nxt w k)^[y] t < w.length - k := by
  rcases y with _ | y
  · exact ht
  · rw [Function.iterate_succ_apply]
    exact (rho_lt_of_lt_runLen (ℓ := ℓ)
      (lt_of_lt_of_le (Nat.lt_of_succ_le hy) (runC_le_runLen _))).1

/-- `nxt^y` never moves backwards. -/
theorem le_iter (t y : ℕ) : t ≤ (nxt w k)^[y] t := by
  have := rho_mono (w := w) (k := k) t (Nat.zero_le y)
  simpa [rho] using this

/-! ### The data and the shape of a group -/

/-- The data of the group at `t`: the transitions at `nxt^y(t)` for `y ≤ c` (that is, at
`t, ρ_0, …, ρ_{c-1}`), padded with `none` to length `β + 1`. -/
def gdat (w : List E) (k ℓ β t : ℕ) : Fin (β + 1) → Option (List E) :=
  fun y => if (y : ℕ) ≤ runC w k ℓ (nxt w k t) then some (trans w k ((nxt w k)^[(y : ℕ)] t))
    else none

/-- The end mark `μ_q` of the group at `t`. -/
def gend (w : List E) (k ℓ t : ℕ) : List E := node w k (runEnd w k ℓ (nxt w k t))

/-- The shape `(case, U, Z, Z°)` of the group at `t` (Section 6.5). -/
def shape (w : List E) (k ℓ t : ℕ) : Bool × List E × List E × List E :=
  if Rep w k ℓ (nxt w k t) then
    (true, (w.drop t).take (runStart w k ℓ (nxt w k t) - t),
      (w.drop (runStart w k ℓ (nxt w k t))).take (runPer w k ℓ (nxt w k t)),
      (w.drop (runEnd w k ℓ (nxt w k t))).take (runPer w k ℓ (nxt w k t)))
  else (false, (w.drop t).take (runEnd w k ℓ (nxt w k t) - t), [], [])

omit [DecidableEq E] in
/-- A window inside a longer window from an earlier start. -/
theorem take_drop_eq_drop_take {t s b : ℕ} (hts : t ≤ s) (hsb : s ≤ b) :
    (w.drop s).take (b - s) = ((w.drop t).take (b - t)).drop (s - t) := by
  rw [List.drop_take, List.drop_drop, show t + (s - t) = s by omega,
    show b - t - (s - t) = b - s by omega]

/-- Lemma 5.3(c) along a group: equal transitions at `nxt^y(t)` and `nxt^y(t')` for `y ≤ c`
give equal distances, equal nodes and equal words up to `nxt^y`, for `y ≤ c + 1`. -/
theorem iter_det (hk : 1 ≤ k) {t t' c : ℕ} (ht : t < w.length - k) (ht' : t' < w.length - k)
    (hc : c ≤ runC w k ℓ (nxt w k t)) (hc' : c ≤ runC w k ℓ (nxt w k t'))
    (htr : ∀ y ≤ c, trans w k ((nxt w k)^[y] t) = trans w k ((nxt w k)^[y] t')) :
    ∀ y ≤ c + 1, (nxt w k)^[y] t - t = (nxt w k)^[y] t' - t' ∧
      node w k ((nxt w k)^[y] t) = node w k ((nxt w k)^[y] t') ∧
      (w.drop t).take ((nxt w k)^[y] t - t) = (w.drop t').take ((nxt w k)^[y] t' - t') := by
  intro y
  induction y with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, Nat.sub_self, List.take_zero, and_true, true_and]
    have h0 := htr 0 (Nat.zero_le _)
    simp only [Function.iterate_zero, id_eq] at h0
    rw [← trans_take, ← trans_take (r := t'), h0]
  | succ y ih =>
    intro hy
    obtain ⟨-, -, ih3⟩ := ih (by omega)
    have ih1 := (ih (by omega)).1
    set P := (nxt w k)^[y] t
    set P' := (nxt w k)^[y] t'
    have hP : P < w.length - k := iter_lt (ℓ := ℓ) ht (by omega)
    have hP' : P' < w.length - k := iter_lt (ℓ := ℓ) ht' (by omega)
    obtain ⟨a1, a2, a3⟩ := arc_det hk hP hP' (htr y (by omega))
    have hs : (nxt w k)^[y + 1] t = nxt w k P := Function.iterate_succ_apply' _ _ _
    have hs' : (nxt w k)^[y + 1] t' = nxt w k P' := Function.iterate_succ_apply' _ _ _
    have htP : t ≤ P := le_iter t y
    have htP' : t' ≤ P' := le_iter t' y
    have hPn := (nxt_spec hP).1
    have hPn' := (nxt_spec hP').1
    rw [hs, hs']
    refine ⟨by omega, a2, ?_⟩
    have split : ∀ (s Q : ℕ), s ≤ Q → Q < nxt w k Q →
        (w.drop s).take (nxt w k Q - s) =
          (w.drop s).take (Q - s) ++ (w.drop Q).take (nxt w k Q - Q) := by
      intro s Q hsQ hQ
      rw [show nxt w k Q - s = (Q - s) + (nxt w k Q - Q) by omega, List.take_add,
        List.drop_drop, show s + (Q - s) = Q by omega]
    rw [split t P htP hPn, split t' P' htP' hPn', ih3, a3]

/-- Lemma 6.5(c), the determinism: for `1 ≤ k ≤ T`, at most `β` marks and `2βℓ ≤ k`, two groups (at
`t, t' < T - k`) with the same data and the same end mark have the same shape. -/
theorem shape_det {β : ℕ} (hk : 1 ≤ k) (hkT : k ≤ w.length) (hβ : (marks w k).card ≤ β)
    (hℓ : 2 * β * ℓ ≤ k) {t t' : ℕ} (ht : t < w.length - k) (ht' : t' < w.length - k)
    (hd : gdat w k ℓ β t = gdat w k ℓ β t') (he : gend w k ℓ t = gend w k ℓ t') :
    shape w k ℓ t = shape w k ℓ t' := by
  have hm : IsMarked w k (nxt w k t) := (nxt_spec ht).2.1
  have hm' : IsMarked w k (nxt w k t') := (nxt_spec ht').2.1
  have hcβ := runC_le (ℓ := ℓ) hm hkT hβ
  have hcβ' := runC_le (ℓ := ℓ) hm' hkT hβ
  -- the two groups have the same `c`
  have hdat : ∀ y : Fin (β + 1), gdat w k ℓ β t y = gdat w k ℓ β t' y := fun y => by rw [hd]
  have hcc : runC w k ℓ (nxt w k t) = runC w k ℓ (nxt w k t') := by
    have h1 := hdat ⟨runC w k ℓ (nxt w k t), by omega⟩
    have h2 := hdat ⟨runC w k ℓ (nxt w k t'), by omega⟩
    simp only [gdat, le_rfl, ↓reduceIte] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · simp only [show ¬ runC w k ℓ (nxt w k t') ≤ runC w k ℓ (nxt w k t) by omega,
        ↓reduceIte] at h2
      exact absurd h2 (by simp)
    · simp only [show ¬ runC w k ℓ (nxt w k t) ≤ runC w k ℓ (nxt w k t') by omega,
        ↓reduceIte] at h1
      exact absurd h1 (by simp)
  set c := runC w k ℓ (nxt w k t) with hc
  have htr : ∀ y ≤ c, trans w k ((nxt w k)^[y] t) = trans w k ((nxt w k)^[y] t') := by
    intro y hy
    have h1 := hdat ⟨y, by omega⟩
    simp only [gdat, show (y : ℕ) ≤ runC w k ℓ (nxt w k t) from hy,
      show (y : ℕ) ≤ runC w k ℓ (nxt w k t') from hcc ▸ hy, ↓reduceIte] at h1
    exact Option.some.inj h1
  have hdet := iter_det (ℓ := ℓ) hk ht ht' le_rfl hcc.le htr
  -- marks of the two runs agree up to `c`
  have hrho : ∀ s y, rho w k (nxt w k s) y = (nxt w k)^[y + 1] s := fun s y =>
    (Function.iterate_succ_apply _ _ _).symm
  have hμ : ∀ y ≤ c, node w k (rho w k (nxt w k t) y) = node w k (rho w k (nxt w k t') y) := by
    intro y hy
    rw [hrho, hrho]
    exact (hdet (y + 1) (by omega)).2.1
  have hrep : Rep w k ℓ (nxt w k t) ↔ Rep w k ℓ (nxt w k t') := by
    rw [rep_iff, rep_iff, ← hcc]
    constructor
    · rintro ⟨y', hy', he'⟩; exact ⟨y', hy', by rw [← hμ y' (by omega), ← hμ c le_rfl]; exact he'⟩
    · rintro ⟨y', hy', he'⟩; exact ⟨y', hy', by rw [hμ y' (by omega), hμ c le_rfl]; exact he'⟩
  unfold shape
  by_cases hr : Rep w k ℓ (nxt w k t)
  · have hr' := hrep.1 hr
    simp only [hr, hr', ↓reduceIte]
    have e2 : runY2 w k ℓ (nxt w k t) = c := by simp [hc, runC, hr]
    have e2' : runY2 w k ℓ (nxt w k t') = c := by simp [hcc, runC, hr']
    obtain ⟨-, h12, he12, -, hmin⟩ := runY_spec hr
    obtain ⟨-, h12', he12', -, hmin'⟩ := runY_spec hr'
    rw [e2] at h12 he12 hmin
    rw [e2'] at h12' he12' hmin'
    -- `y₁` agrees
    have e1 : runY1 w k ℓ (nxt w k t) = runY1 w k ℓ (nxt w k t') := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact hmin' _ hl (by rw [← hμ _ (by omega), ← hμ c le_rfl]; exact he12)
      · exact hmin _ hl (by rw [hμ _ (by omega), hμ c le_rfl]; exact he12')
    set y1 := runY1 w k ℓ (nxt w k t)
    have hs : runStart w k ℓ (nxt w k t) = (nxt w k)^[y1 + 1] t := hrho _ _
    have hs' : runStart w k ℓ (nxt w k t') = (nxt w k)^[y1 + 1] t' := by
      rw [runStart, ← e1]; exact hrho _ _
    have hp : runPer w k ℓ (nxt w k t) = (nxt w k)^[c + 1] t - (nxt w k)^[y1 + 1] t := by
      rw [runPer, e2, hrho, hrho]
    have hp' : runPer w k ℓ (nxt w k t') = (nxt w k)^[c + 1] t' - (nxt w k)^[y1 + 1] t' := by
      rw [runPer, e2', ← e1, hrho, hrho]
    obtain ⟨d1, -, w1⟩ := hdet (y1 + 1) (by omega)
    obtain ⟨d2, -, w2⟩ := hdet (c + 1) le_rfl
    have hle1 := le_iter (w := w) (k := k) t (y1 + 1)
    have hle1' := le_iter (w := w) (k := k) t' (y1 + 1)
    have hle2 : (nxt w k)^[y1 + 1] t ≤ (nxt w k)^[c + 1] t := by
      rw [← hrho, ← hrho]; exact rho_mono _ (by omega)
    have hle2' : (nxt w k)^[y1 + 1] t' ≤ (nxt w k)^[c + 1] t' := by
      rw [← hrho, ← hrho]; exact rho_mono _ (by omega)
    have hpp : runPer w k ℓ (nxt w k t) = runPer w k ℓ (nxt w k t') := by
      rw [hp, hp']; omega
    have hπk : runPer w k ℓ (nxt w k t) ≤ k := by
      have := (run_rep hm hkT hβ hℓ hr).2.1
      have : β * ℓ ≤ k := by nlinarith
      omega
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only
      rw [hs, hs', w1]
    · simp only
      rw [hs, hs', hp, hp', take_drop_eq_drop_take hle1 hle2, take_drop_eq_drop_take hle1' hle2',
        w2, d1]
    · simp only
      have hz : ∀ s, (w.drop (runEnd w k ℓ (nxt w k s))).take (runPer w k ℓ (nxt w k t)) =
          (gend w k ℓ s).take (runPer w k ℓ (nxt w k t)) := by
        intro s
        rw [gend, node, List.take_take, min_eq_left hπk]
      rw [← hpp, hz, hz, he]
  · have hr' : ¬ Rep w k ℓ (nxt w k t') := fun h => hr (hrep.2 h)
    simp only [hr, hr', ↓reduceIte]
    have e : runEnd w k ℓ (nxt w k t) = (nxt w k)^[c + 1] t := by
      rw [runEnd, ← hrho]; simp [hc, runC, hr]
    have e' : runEnd w k ℓ (nxt w k t') = (nxt w k)^[c + 1] t' := by
      rw [runEnd, ← hrho, hcc]; simp [runC, hr']
    rw [e, e', (hdet (c + 1) le_rfl).2.2]

/-- The data of a group lie in a set of size at most `(β' + 1)^{β + 1} β`. -/
theorem gdat_mem {β : ℕ} (hkT : k ≤ w.length) {t : ℕ} (htm : IsMarked w k t)
    (ht : t < w.length - k) :
    (gdat w k ℓ β t, gend w k ℓ t) ∈
      Fintype.piFinset (fun _ : Fin (β + 1) => insert none ((trMarks w k).image some)) ×ˢ
        marks w k := by
  refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun y => ?_, ?_⟩
  · simp only [gdat]
    split_ifs with hy
    · refine mem_insert_of_mem (mem_image.2 ⟨_, ?_, rfl⟩)
      have hlt := iter_lt (ℓ := ℓ) ht hy
      have hmk : IsMarked w k ((nxt w k)^[(y : ℕ)] t) := by
        rcases (y : ℕ) with _ | y'
        · exact htm
        · rw [Function.iterate_succ_apply]; exact rho_marked (nxt_spec ht).2.1 y'
      refine mem_filter.2 ⟨trans_mem_facs (by omega), ?_⟩
      rw [trans_take]; exact hmk.2
    · exact mem_insert_self _ _
  · exact mem_filter.2 ⟨node_mem_facs (by
      have := runEnd_le (ℓ := ℓ) (nxt_le (w := w) (k := k) ht.le); omega),
      (rho_marked (nxt_spec ht).2.1 _).2⟩

/-- Lemma 6.5(c): over any set of group starts (marked positions `< T - k`), at most
`(β' + 1)^{β + 1} β` shapes occur. -/
theorem card_image_shape_le {β β' : ℕ} (hk : 1 ≤ k) (hkT : k ≤ w.length)
    (hβ : (marks w k).card ≤ β) (hβ' : (trMarks w k).card ≤ β') (hℓ : 2 * β * ℓ ≤ k)
    (S : Finset ℕ) (hS : ∀ t ∈ S, IsMarked w k t ∧ t < w.length - k) :
    (S.image (shape w k ℓ)).card ≤ (β' + 1) ^ (β + 1) * β := by
  refine le_trans (card_image_le_of_factor (g := fun t => (gdat w k ℓ β t, gend w k ℓ t))
    fun a ha b hb hab => ?_) ?_
  · simp only [Prod.mk.injEq] at hab
    exact shape_det hk hkT hβ hℓ (hS a ha).2 (hS b hb).2 hab.1 hab.2
  · refine le_trans (card_le_card (t := Fintype.piFinset
        (fun _ : Fin (β + 1) => insert none ((trMarks w k).image some)) ×ˢ marks w k) ?_) ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      exact gdat_mem hkT (hS t ht).1 (hS t ht).2
    · rw [card_product, Fintype.card_piFinset]
      refine Nat.mul_le_mul ?_ hβ
      have : ∀ i ∈ (univ : Finset (Fin (β + 1))),
          (insert none ((trMarks w k).image some)).card ≤ β' + 1 := fun _ _ =>
        le_trans (card_insert_le _ _) (Nat.add_le_add_right (le_trans card_image_le hβ') 1)
      have h := prod_le_pow_card _ _ _ this
      simpa using h

/-! ### The threshold between short and long arcs -/

/-- The arc lengths `nxt r - r` at marked positions take at most `#trMarks` values, since each
is determined by the transition at `r` (Lemma 5.3(c)). -/
theorem card_gaps_le (hk : 1 ≤ k) :
    (((range (w.length - k)).filter (IsMarked w k)).image fun r => nxt w k r - r).card ≤
      (trMarks w k).card := by
  refine le_trans (card_image_le_of_factor (g := trans w k) fun a ha b hb hab => ?_) ?_
  · exact (arc_det hk (mem_range.1 (mem_filter.1 ha).1) (mem_range.1 (mem_filter.1 hb).1) hab).1
  · refine card_le_card fun u hu => ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hu
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    rw [mem_range] at hr1
    refine mem_filter.2 ⟨trans_mem_facs (by omega), ?_⟩
    rw [trans_take]; exact hr2.2

/-- The choice of the threshold (replacing the subsequence of Lemma 5.4): for `D ≥ 2` there is
`ℓ` with `D ℓ ≤ k` such that every arc at a marked position is short (length `≤ ℓ`) or long
(length `> k / D^{β'}`, in the form `k < length · D^{β'}`). -/
theorem exists_short_long {β' D : ℕ} (hk : 1 ≤ k) (hD : 2 ≤ D)
    (hβ' : (trMarks w k).card ≤ β') :
    ∃ ℓ, D * ℓ ≤ k ∧ ∀ r, IsMarked w k r → r < w.length - k →
      nxt w k r - r ≤ ℓ ∨ k < (nxt w k r - r) * D ^ β' := by
  set G := ((range (w.length - k)).filter (IsMarked w k)).image fun r => nxt w k r - r
  have hG : G.card ≤ β' := le_trans (card_gaps_le hk) hβ'
  have hD0 : 0 < D := by omega
  have hex : ∃ s, s ≤ β' ∧ ∀ g ∈ G, g ≤ k / D ^ (s + 1) ∨ k / D ^ s < g := by
    by_contra hcon
    push Not at hcon
    choose f hf using fun (s : ℕ) (hs : s ∈ range (β' + 1)) => hcon s (by
      simpa [Nat.lt_succ_iff] using mem_range.1 hs)
    have hinj : ∀ s (hs : s ∈ range (β' + 1)) s' (hs' : s' ∈ range (β' + 1)),
        f s hs = f s' hs' → s = s' := by
      intro s hs s' hs' he
      by_contra hne
      have key : ∀ a (ha : a ∈ range (β' + 1)) b (hb : b ∈ range (β' + 1)), a < b →
          f b hb < f a ha := by
        intro a ha b hb hab
        have h1 := (hf b hb).2.2
        have h2 := (hf a ha).2.1
        have h3 : k / D ^ b ≤ k / D ^ (a + 1) :=
          Nat.div_le_div_left (Nat.pow_le_pow_right hD0 hab) (Nat.pow_pos hD0)
        omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd he (key s hs s' hs' h).ne'
      · exact absurd he (key s' hs' s hs h).ne
    have hcard := card_le_card_of_injOn (s := (range (β' + 1)).attach) (t := G)
      (fun x => f x.1 x.2) (fun x _ => (hf x.1 x.2).1)
      (fun x _ y _ hxy => Subtype.ext (hinj _ _ _ _ hxy))
    rw [card_attach, card_range] at hcard
    omega
  obtain ⟨s, hs, hsG⟩ := hex
  refine ⟨k / D ^ (s + 1), ?_, fun r hr hrT => ?_⟩
  · calc D * (k / D ^ (s + 1)) ≤ D ^ (s + 1) * (k / D ^ (s + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) D)
      _ ≤ k := Nat.mul_div_le k _
  · have hmem : nxt w k r - r ∈ G := mem_image.2 ⟨r, mem_filter.2 ⟨mem_range.2 hrT, hr⟩, rfl⟩
    rcases hsG _ hmem with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have h1 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (n := s) hD0)).1 h
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD0 hs))

end FG

end CycleProductsFactorComplexityAffineWalks
