/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Periods on intervals (Section 3.2)

A word `w` (a list) has period `p` on the interval `[a, b)` if `w_x = w_{x+p}` whenever
`a ≤ x` and `x + p < b`. This file proves the facts on periods used in Lemma 5.5 and
Lemma 6.3(a):

* Lemma 3.3(a) on an interval, from the Fine–Wilf theorem of Mathlib (`List.HasPeriod.gcd`);
* the gluing step of Lemma 5.5, in the form `periodOn_glue`: a period `p` on `[a, b)` extends
  to `[a, b')` if `[a', b')` has a period `p'` and the overlap `[a', b)` has length at least
  `p + p'`. This replaces Lemma 3.3(b) together with the induction on `gcd(π_0, …, π_y)` of the
  written proof: the period `π` itself is carried along, since `gcd(p, p')` divides `p`;
* (5.1): two equal factors of length `k` at `r ≤ r'` give the period `r' - r` on `[r, r' + k)`;
* the shape of a factor of a periodic word: `w[t, t + L) = Z^c Z'` and `w[t + L, t + L + π) =
  Z'' Z'` with `Z = Z' Z''`, `|Z'| = L mod π` (used in Lemma 6.3(a)).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe v

variable {α : Type v}

/-- `PeriodOn w p a b`: the word `w` has period `p` on the interval `[a, b)`, that is
`w_x = w_{x+p}` whenever `a ≤ x` and `x + p < b` (Section 3.2). Letters are read with `getElem?`,
so the statement makes sense for every `b`; it is used with `b ≤ |w|`. -/
def PeriodOn (w : List α) (p a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x + p < b → w[x]? = w[x + p]?

/-- A period on an interval is a period on every subinterval. -/
theorem PeriodOn.mono {w : List α} {p a b a' b' : ℕ} (h : PeriodOn w p a b) (ha : a ≤ a')
    (hb : b' ≤ b) : PeriodOn w p a' b' :=
  fun x hx hxb => h x (le_trans ha hx) (lt_of_lt_of_le hxb hb)

/-- Positions in the interval that differ by a multiple of the period carry the same letter
(Section 3.2). -/
theorem PeriodOn.iterate {w : List α} {p a b : ℕ} (h : PeriodOn w p a b) {x : ℕ} (hx : a ≤ x) :
    ∀ c, x + p * c < b → w[x]? = w[x + p * c]?
  | 0, _ => by simp
  | c + 1, hc => by
    have h1 := h.iterate hx c (by nlinarith)
    have h2 := h (x + p * c) (by omega) (by nlinarith)
    rw [h1, h2]
    congr 1
    ring

/-- A period `g` on an interval gives every multiple of `g` as a period (Section 3.2). -/
theorem PeriodOn.of_dvd {w : List α} {g p a b : ℕ} (h : PeriodOn w g a b) (hd : g ∣ p) :
    PeriodOn w p a b := by
  obtain ⟨c, rfl⟩ := hd
  exact fun x hx hxb => h.iterate hx c hxb

/-- The window `w[a, b)` read as a list has period `p` in the sense of Mathlib exactly when `w`
has period `p` on `[a, b)`; this is how the Fine–Wilf theorem is transported to intervals. -/
theorem periodOn_iff_hasPeriod {w : List α} {p a b : ℕ} (hb : b ≤ w.length) :
    PeriodOn w p a b ↔ ((w.drop a).take (b - a)).HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?]
  simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
  constructor
  · intro h i hi
    simp only [show i < b - a from by omega, show i + p < b - a from by omega, ↓reduceIte]
    have := h (a + i) (by omega) (by omega)
    rw [this]
    congr 1
    omega
  · intro h x hx hxb
    have := h (x - a) (by omega)
    simp only [show x - a < b - a from by omega, show x - a + p < b - a from by omega,
      ↓reduceIte] at this
    rw [show x = a + (x - a) by omega, this]
    congr 1
    omega

/-- Lemma 3.3(a), weak Fine–Wilf on an interval: periods `p` and `q` on an interval of length
at least `p + q` give the period `gcd(p, q)`. -/
theorem PeriodOn.gcd {w : List α} {p q a b : ℕ} (hp : PeriodOn w p a b) (hq : PeriodOn w q a b)
    (hlen : a + p + q ≤ b) (hb : b ≤ w.length) : PeriodOn w (p.gcd q) a b := by
  rw [periodOn_iff_hasPeriod hb] at hp hq ⊢
  refine hp.gcd hq ?_
  simp only [List.length_take, List.length_drop]
  omega

/-- The gluing step in the proof of Lemma 5.5 (it replaces Lemma 3.3(b)): if `w` has period `p`
on `[a, b)` and period `p' ≥ 1` on `[a', b')`, with `a ≤ a'`, `b ≤ b'` and an overlap `[a', b)`
of length at least `p + p'`, then `w` has period `p` on `[a, b')`. -/
theorem periodOn_glue {w : List α} {p p' a b a' b' : ℕ} (h : PeriodOn w p a b)
    (h' : PeriodOn w p' a' b') (hp' : 0 < p') (haa : a ≤ a') (hov : a' + p + p' ≤ b)
    (hbb : b ≤ b') (hb' : b' ≤ w.length) : PeriodOn w p a b' := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · subst hp0; intro x _ _; simp
  -- the overlap has period `g = gcd(p, p')`
  have hO : PeriodOn w (p.gcd p') a' b :=
    (h.mono haa le_rfl).gcd (h'.mono le_rfl hbb) hov (le_trans hbb hb')
  -- hence the whole of `[a', b')` has period `g`
  have hJ : PeriodOn w (p.gcd p') a' b' := by
    intro x hx hxb
    set g := p.gcd p'
    have hg : g ≤ p := Nat.le_of_dvd hp0 (Nat.gcd_dvd_left p p')
    set y := a' + (x - a') % p'
    have hmod : (x - a') % p' < p' := Nat.mod_lt _ hp'
    have hxy : x = y + p' * ((x - a') / p') := by
      have := Nat.mod_add_div (x - a') p'
      omega
    have e1 := h'.iterate (x := y) (by omega) ((x - a') / p') (by omega)
    have e2 := h'.iterate (x := y + g) (by omega) ((x - a') / p') (by omega)
    have e3 := hO y (by omega) (by omega)
    rw [hxy, ← e1, e3, e2]
    congr 1
    ring
  have hJp : PeriodOn w p a' b' := hJ.of_dvd (Nat.gcd_dvd_left p p')
  intro x hx hxb
  by_cases hxp : x + p < b
  · exact h x hx hxp
  · exact hJp x (by omega) hxb

/-- (5.1): if the factors of length `k` at `r ≤ r'` are equal and `r' + k ≤ |w|`, then `w` has
period `r' - r` on `[r, r' + k)`. -/
theorem periodOn_of_take_eq {w : List α} {r r' k : ℕ} (hrr : r ≤ r')
    (h : (w.drop r).take k = (w.drop r').take k) : PeriodOn w (r' - r) r (r' + k) := by
  intro x hx hxb
  have := congrArg (fun l : List α => l[x - r]?) h
  simp only [List.getElem?_take, List.getElem?_drop] at this
  simp only [show x - r < k from by omega, ↓reduceIte] at this
  rw [show x = r + (x - r) by omega, this]
  congr 1
  omega

/-- Shifting a window of a periodic word by its period does not change the window
(Section 3.2): `w[s + p, s + p + X) = w[s, s + X)` when `[s, s + p + X) ⊆ [a, b)`. -/
theorem PeriodOn.take_drop_add {w : List α} {p a b s X : ℕ} (h : PeriodOn w p a b) (hs : a ≤ s)
    (hX : s + p + X ≤ b) :
    (w.drop (s + p)).take X = (w.drop s).take X := by
  apply List.ext_getElem?
  intro d
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with hd
  · rw [h (s + d) (by omega) (by omega)]
    congr 1
    omega
  · rfl

/-- Shifting a window by a multiple of the period, the iterated form of
`PeriodOn.take_drop_add`. -/
theorem PeriodOn.take_drop_add_mul {w : List α} {p a b s X : ℕ} (h : PeriodOn w p a b)
    (hs : a ≤ s) :
    ∀ c, s + p * c + X ≤ b → (w.drop (s + p * c)).take X = (w.drop s).take X
  | 0, _ => by simp
  | c + 1, hc => by
    rw [show s + p * (c + 1) = (s + p * c) + p by ring,
      h.take_drop_add (by omega) (by nlinarith)]
    exact h.take_drop_add_mul hs c (by nlinarith)

/-- One period peeled off a long factor of a periodic word: `w[t, t + L) = Z w[t, t + L - π)`
with `Z = w[t, t + π)`, when `π ≤ L` and `t + L ≤ E ≤ |w|`. -/
theorem PeriodOn.take_eq_append {w : List α} {π t E L : ℕ} (h : PeriodOn w π t E)
    (hπL : π ≤ L) (hL : t + L ≤ E) :
    (w.drop t).take L = (w.drop t).take π ++ (w.drop t).take (L - π) := by
  have e1 : (w.drop t).take L = (w.drop t).take π ++ (w.drop (t + π)).take (L - π) := by
    conv_lhs => rw [show L = π + (L - π) by omega, List.take_add, List.drop_drop]
  rw [e1, h.take_drop_add le_rfl (by omega)]

/-- Lemma 6.3(a), the shape of a long factor of a periodic word: if `w` has period `π ≥ 1` on
`[t, E)` and `t + L + π ≤ E ≤ |w|`, then with `Z = w[t, t + π)` the factor `w[t, t + L)` is
`Z^{L / π}` followed by the prefix of `Z` of length `L mod π`. -/
theorem PeriodOn.take_eq_flatten {w : List α} {π t E : ℕ} (h : PeriodOn w π t E) (hπ : 0 < π)
    (L : ℕ) (hL : t + L + π ≤ E) : (w.drop t).take L =
      (List.replicate (L / π) ((w.drop t).take π)).flatten ++ ((w.drop t).take π).take (L % π) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hLπ : L < π
    · rw [Nat.div_eq_of_lt hLπ, Nat.mod_eq_of_lt hLπ, List.take_take, min_eq_left hLπ.le]
      simp
    · have ih' := ih (L - π) (by omega) (by omega)
      rw [Nat.div_eq_sub_div hπ (by omega), Nat.mod_eq_sub_mod (by omega), List.replicate_succ,
        List.flatten_cons, List.append_assoc, ← ih']
      exact h.take_eq_append (by omega) (by omega)

/-- Lemma 6.3(a), the next period of a periodic word: under the hypotheses of
`PeriodOn.take_eq_flatten`, `w[t + L, t + L + π)` is the rotation `Z'' Z'` of `Z = Z' Z''`,
where `|Z'| = L mod π`. -/
theorem PeriodOn.take_drop_rotate {w : List α} {π t E L : ℕ} (h : PeriodOn w π t E) (hπ : 0 < π)
    (hL : t + L + π ≤ E) :
    (w.drop (t + L)).take π =
      ((w.drop t).take π).drop (L % π) ++ ((w.drop t).take π).take (L % π) := by
  have hLdm := Nat.mod_add_div L π
  have hm : L % π < π := Nat.mod_lt _ hπ
  have h1 : (w.drop (t + L)).take π = (w.drop (t + L % π)).take π := by
    have := h.take_drop_add_mul (s := t + L % π) (X := π) (by omega) (L / π)
      (by nlinarith)
    rw [← this]
    congr 2
    omega
  have key : ∀ m s, m ≤ π →
      (w.drop s).take π = (w.drop s).take (π - m) ++ (w.drop (s + (π - m))).take m := by
    intro m s hm
    rw [← List.drop_drop, ← List.take_add, Nat.sub_add_cancel hm]
  have h2 : (w.drop (t + L % π)).take π =
      (w.drop (t + L % π)).take (π - L % π) ++ (w.drop (t + π)).take (L % π) := by
    rw [key (L % π) (t + L % π) hm.le, show t + L % π + (π - L % π) = t + π by omega]
  have h3 : ((w.drop t).take π).drop (L % π) = (w.drop (t + L % π)).take (π - L % π) := by
    rw [List.drop_take, List.drop_drop]
  have h4 : ((w.drop t).take π).take (L % π) = (w.drop t).take (L % π) := by
    rw [List.take_take, min_eq_left hm.le]
  rw [h1, h2, h3, h4, h.take_drop_add le_rfl (by omega)]

end CycleProductsFactorComplexityAffineWalks
