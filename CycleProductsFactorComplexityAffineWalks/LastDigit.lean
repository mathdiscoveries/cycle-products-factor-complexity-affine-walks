/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Theorem B from condition (II) for a digit graph

Section 11 of the written proof, with one change of bookkeeping. Here `b ≥ 2`, `b ≡ 2 (mod 4)` and
`m = b / 2` is odd. The residue graph `G_b` of the written proof has one edge `e(r, ε)` for every
residue `r` mod `m` and parity `ε`; by the Chinese remainder theorem these pairs are exactly the
digits `c = x mod b`. So the graph used here, `digitGraph b`, has the vertices `Fin m` and one edge
for every digit `c < b`, from `c mod m` to `T_b(c) mod m`, with slope `1/2` and translation `0` if
`c` is even, and slope `c/2` and translation `1/2` if `c` is odd. This is `G_b` with each edge
`e(r, ε)` named by its digit `c(r, ε)`; the target is written `T_b(c) mod m` instead of `2⁻¹ r` or
`2⁻¹ (r² + 1)`.

* `digitGraph_condI`: every slope is an odd number over `2` (Lemma 11.1(b)), so (I) holds.
* `tendsto_of_condII`: the argument of Section 11.2, for every even `b ≥ 2`, in a form that also
  gives Proposition 11.6 (in `DigitWords`).
* `theoremB_of_condII`: if (II) holds for `digitGraph b`, every orbit of `T_b` with a positive
  start is eventually periodic or has `P(n)/n → ∞` (the proof of Theorem B in Section 11.2).
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

open Finset Filter

/-- The slope of the edge of digit `c`: `1/2` for even `c` and `c/2` for odd `c`. -/
def digitSlope (c : ℕ) : ℚ := if c % 2 = 0 then 1 / 2 else (c : ℚ) / 2

/-- The translation of the edge of digit `c`: `0` for even `c` and `1/2` for odd `c`. -/
def digitTransl (c : ℕ) : ℚ := if c % 2 = 0 then 0 else 1 / 2

/-- The slopes of the digit graph are positive; this is the positivity field of
`digitGraph`. -/
theorem digitSlope_pos (c : ℕ) : 0 < digitSlope c := by
  unfold digitSlope
  split_ifs with h
  · norm_num
  · have : (1 : ℚ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    positivity

/-- `b ≡ 2 (mod 4)` gives `b / 2 > 0`; used as the proof argument of `digitGraph`. -/
theorem half_pos_of_mod_four {b : ℕ} (hb : b % 4 = 2) : 0 < b / 2 := by omega

/-- The digit graph of `T_b`: vertices the residues `r < m = b / 2`, one edge for every digit
`c < b`, from `c mod m` to `T_b(c) mod m`, with slope `digitSlope c`. Read with the
translations `digitTransl`, it is the residue graph `G_b` of Section 11.1 with each edge named
by its digit. -/
def digitGraph (b : ℕ) (hb : 0 < b / 2) : SlopeGraph (Fin (b / 2)) (Fin b) where
  src c := ⟨c.val % (b / 2), Nat.mod_lt _ hb⟩
  tgt c := ⟨lastDigitMap b c.val % (b / 2), Nat.mod_lt _ hb⟩
  slope c := digitSlope c.val
  slope_pos c := digitSlope_pos c.val

section Arithmetic

variable {b : ℕ}

/-- Lemma 11.1(a) as an identity of rationals, for every even `b`: `T_b(x) = a_e x + b_e` for the
edge `e` of the digit `x mod b`. -/
theorem lastDigitMap_eq (hb : b % 2 = 0) (x : ℕ) :
    (lastDigitMap b x : ℚ) = digitSlope (x % b) * x + digitTransl (x % b) := by
  have h2 : x % b % 2 = x % 2 := Nat.mod_mod_of_dvd x (by omega)
  unfold lastDigitMap digitSlope digitTransl
  rw [h2]
  split_ifs with hx
  · rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero hx) (by norm_num)]
    push_cast
    ring
  · have hc : (x % b) % 2 = 1 := by omega
    have hdvd : 2 ∣ x % b * x + 1 := by
      have : (x % b * x + 1) % 2 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, hc, show x % 2 = 1 by omega]
      exact Nat.dvd_of_mod_eq_zero this
    rw [Nat.cast_div hdvd (by norm_num)]
    push_cast
    ring

/-- The target of the edge of `x mod b` is `T_b(x) mod m`: the residue of `T_b(x)` modulo `m`
depends only on the digit `x mod b` (Lemma 11.1(a)). -/
theorem lastDigitMap_mod_half (hb : b % 4 = 2) (x : ℕ) :
    lastDigitMap b x % (b / 2) = lastDigitMap b (x % b) % (b / 2) := by
  set m := b / 2 with hm
  have hbm : b = 2 * m := by omega
  have hx : x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
  set c := x % b with hc
  set k := x / b with hk
  have hcc : c % b = c := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have h2 : c % 2 = x % 2 := Nat.mod_mod_of_dvd x (by omega)
  unfold lastDigitMap
  rw [hcc, h2]
  split_ifs with he
  · have : x / 2 = c / 2 + m * k := by
      rw [hx, hbm, show c + 2 * m * k = c + 2 * (m * k) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    rw [this, Nat.add_mul_mod_self_left]
  · have : (c * x + 1) / 2 = (c * c + 1) / 2 + (c * k) * m := by
      have e : c * x + 1 = c * c + 1 + 2 * ((c * k) * m) := by
        rw [hx, hbm]
        ring
      rw [e, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [this, Nat.add_mul_mod_self_right]

/-- The Chinese remainder theorem for `b = 2m` with `m` odd: the digit `x mod b` is determined
by `x mod m` and the parity of `x`. -/
theorem mod_eq_of_mod_half (hb : b % 4 = 2) {x x' : ℕ} (hm : x % (b / 2) = x' % (b / 2))
    (h2 : x % 2 = x' % 2) : x % b = x' % b := by
  have hbm : b = b / 2 * 2 := by omega
  have hcop : (b / 2).Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.2 (by omega)
  have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hm, h2⟩
  rw [← hbm] at this
  exact this

/-- Lemma 11.2, for every even `b ≥ 2`: `T_b(x) ≤ (b / 2) x` for every positive integer `x`. -/
theorem lastDigitMap_le (hb : b % 2 = 0) (hb0 : 0 < b) {x : ℕ} (hx : 0 < x) :
    lastDigitMap b x ≤ b / 2 * x := by
  unfold lastDigitMap
  split_ifs
  · calc x / 2 ≤ x := Nat.div_le_self _ _
      _ ≤ b / 2 * x := Nat.le_mul_of_pos_left _ (by omega)
  · apply Nat.div_le_of_le_mul
    have h1 : x % b + 1 ≤ 2 * (b / 2) := by
      have := Nat.mod_lt x (show 0 < b by omega)
      omega
    have h2 := Nat.mul_le_mul_right x h1
    nlinarith

/-- For even `b`, `T_b` maps positive integers to positive integers. -/
theorem lastDigitMap_pos (hb : b % 2 = 0) {x : ℕ} (hx : 0 < x) : 0 < lastDigitMap b x := by
  unfold lastDigitMap
  split_ifs with he
  · omega
  · have h1 : 1 ≤ x % b := by
      have : x % b % 2 = x % 2 := Nat.mod_mod_of_dvd x (by omega)
      omega
    have : 2 ≤ x % b * x + 1 := by nlinarith
    omega

end Arithmetic

/-- Lemma 11.1(b) for a general graph whose edges are digits: every slope is an odd number over `2`,
so a product of `ℓ ≥ 1` slopes is an odd number over `2 ^ ℓ` and never an integer; hence (I)
holds. -/
theorem condI_of_digitSlope {V : Type*} {b : ℕ} (G : SlopeGraph V (Fin b))
    (hG : ∀ c, G.slope c = digitSlope c.val) : G.CondI := by
  have hslope : ∀ e, ∃ o : ℕ, Odd o ∧ G.slope e = (o : ℚ) / 2 := by
    intro e
    rw [hG]
    unfold digitSlope
    split_ifs with h
    · exact ⟨1, odd_one, by norm_num⟩
    · exact ⟨e.val, Nat.odd_iff.2 (by omega), rfl⟩
  have hlist : ∀ C : List (Fin b), ∃ o : ℕ, Odd o ∧
      (C.map G.slope).prod = (o : ℚ) / 2 ^ C.length := by
    intro C
    induction C with
    | nil => exact ⟨1, odd_one, by simp⟩
    | cons e C ih =>
      obtain ⟨o, ho, hC⟩ := ih
      obtain ⟨o', ho', he⟩ := hslope e
      refine ⟨o' * o, ho'.mul ho, ?_⟩
      rw [List.map_cons, List.prod_cons, hC, he, List.length_cons, pow_succ]
      push_cast
      field_simp
  have hms : ∀ S : Multiset (List (Fin b)), ∃ o : ℕ, Odd o ∧
      (S.map fun C => (C.map G.slope).prod).prod = (o : ℚ) / 2 ^ (S.map List.length).sum := by
    intro S
    induction S using Multiset.induction_on with
    | empty => exact ⟨1, odd_one, by simp⟩
    | cons C S ih =>
      obtain ⟨o, ho, hS⟩ := ih
      obtain ⟨o', ho', hC⟩ := hlist C
      refine ⟨o' * o, ho'.mul ho, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, hS, hC, Multiset.map_cons, Multiset.sum_cons,
        pow_add]
      push_cast
      field_simp
  rintro ⟨w, S, hS0, hS, z, hz⟩
  obtain ⟨o, ho, hprod⟩ := hms S
  obtain ⟨C, hC⟩ := Multiset.exists_mem_of_ne_zero hS0
  have hlen : 1 ≤ (S.map List.length).sum := by
    have h1 : C.length ≤ (S.map List.length).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hC)
    have h2 : 0 < C.length := List.length_pos_of_ne_nil (hS C hC).1.1
    omega
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (S.map List.length).sum = ℓ + 1 := ⟨_, (Nat.sub_add_cancel hlen).symm⟩
  rw [hz, hℓ] at hprod
  have hq : (o : ℚ) = z * 2 ^ (ℓ + 1) := by
    rw [hprod]
    field_simp
  have hint : (o : ℤ) = 2 * (z * 2 ^ ℓ) := by
    have : ((o : ℤ) : ℚ) = ((2 * (z * 2 ^ ℓ) : ℤ) : ℚ) := by
      push_cast
      rw [hq]
      ring
    exact_mod_cast this
  obtain ⟨k, hk⟩ := ho
  omega

/-- Lemma 11.1(b): the digit graph satisfies (I). -/
theorem digitGraph_condI {b : ℕ} (hb : b % 4 = 2) :
    (digitGraph b (half_pos_of_mod_four hb)).CondI :=
  condI_of_digitSlope _ fun _ => rfl

section TheoremB

variable {b : ℕ}

/-- For `b = 2m` with `m` odd, the digits of `T_b`-orbit points at the times `t + j`, `j < n`,
are determined by the residue of the point at time `t` modulo `m` and the parities at those
times (Lemma 11.1(c)). -/
theorem orbit_digits_eq (hb : b % 4 = 2) (x₀ t t' n : ℕ)
    (hm : (lastDigitMap b)^[t] x₀ % (b / 2) = (lastDigitMap b)^[t'] x₀ % (b / 2))
    (hpar : ∀ j < n, (lastDigitMap b)^[t + j] x₀ % 2 = (lastDigitMap b)^[t' + j] x₀ % 2) :
    ∀ j < n, (lastDigitMap b)^[t + j] x₀ % b = (lastDigitMap b)^[t' + j] x₀ % b := by
  have hres : ∀ j < n,
      (lastDigitMap b)^[t + j] x₀ % (b / 2) = (lastDigitMap b)^[t' + j] x₀ % (b / 2) := by
    intro j
    induction j with
    | zero => intro _; simpa using hm
    | succ j ih =>
      intro hj
      have hd := mod_eq_of_mod_half hb (ih (by omega)) (hpar j (by omega))
      rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
        Function.iterate_succ_apply', lastDigitMap_mod_half hb, hd, ← lastDigitMap_mod_half hb]
  exact fun j hj => mod_eq_of_mod_half hb (hres j hj) (hpar j hj)

/-- Two finite sets of values of `f` and `g` on `s`: if `g i = g i'` forces `f i = f i'`, then
`f` takes at most as many values as `g`. This turns "a factor is determined by a residue and a
parity word" into a bound on the number of factors. -/
theorem card_image_le_of_determined {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ i ∈ s, ∀ i' ∈ s, g i = g i' → f i = f i') : (s.image f).card ≤ (s.image g).card := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    have : Nonempty α := ⟨i₀⟩
    refine card_le_card_of_surjOn (fun p => f (Function.invFunOn g (s : Set α) p)) ?_
    intro l hl
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (by exact_mod_cast hl)
    refine ⟨g i, by exact_mod_cast mem_image_of_mem g hi, ?_⟩
    have hex : ∃ a ∈ (s : Set α), g a = g i := ⟨i, hi, rfl⟩
    exact h _ (Function.invFunOn_mem hex) i hi (Function.invFunOn_eq hex)
  · rw [not_nonempty_iff_eq_empty.1 hs]
    simp

/-- The parity words of an orbit form a finite set, so `parityComplexity` is its size. -/
theorem parityWords_finite (x₀ n : ℕ) :
    (Set.range fun t : ℕ => fun i : Fin n => (lastDigitMap b)^[t + i.val] x₀ % 2).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.Iio 2) fun _ => Set.finite_Iio 2).subset ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, true_imp_iff]
  intro i
  exact Nat.mod_lt _ (by norm_num)

/-- The walk of a `T_b`-orbit segment through the digit graph: the edges of the digits
`x_{y+j} mod b`, `j < L`. -/
def orbitWalk (hb0 : 0 < b) (x₀ y L : ℕ) : List (Fin b) :=
  List.ofFn fun j : Fin L => ⟨(lastDigitMap b)^[y + j.val] x₀ % b, Nat.mod_lt _ hb0⟩

/-- Lemma 11.1(c), last part: a block of the digit walk has at most `m P(n)` factors of
length `n`. -/
theorem factorCount_orbitWalk_le (hb : b % 4 = 2) (x₀ y L n : ℕ) :
    factorCount (orbitWalk (show 0 < b by omega) x₀ y L) n ≤
      b / 2 * parityComplexity b x₀ n := by
  set W := orbitWalk (show 0 < b by omega) x₀ y L with hW
  set f : ℕ → List (Fin b) := fun i => (W.drop i).take n with hf
  set g : ℕ → ℕ × (Fin n → ℕ) := fun i => ((lastDigitMap b)^[y + i] x₀ % (b / 2),
    fun j : Fin n => (lastDigitMap b)^[(y + i) + j.val] x₀ % 2) with hg
  have hWlen : W.length = L := by simp [hW, orbitWalk]
  have hdet : ∀ i ∈ range (W.length + 1 - n), ∀ i' ∈ range (W.length + 1 - n),
      g i = g i' → f i = f i' := by
    intro i hi i' hi' hgi
    rw [mem_range, hWlen] at hi hi'
    simp only [hg, Prod.mk.injEq] at hgi
    obtain ⟨hres, hpar⟩ := hgi
    have hd := orbit_digits_eq hb x₀ (y + i) (y + i') n hres
      (fun j hj => congrFun hpar ⟨j, hj⟩)
    apply List.ext_getElem
    · simp [hf, hWlen]; omega
    · intro j h1 h2
      simp only [hf, List.getElem_take, List.getElem_drop, hW, orbitWalk, List.getElem_ofFn]
      have hjn : j < n := by simp [hf] at h1; omega
      ext
      simp only
      rw [show y + (i + j) = y + i + j by ring, show y + (i' + j) = y + i' + j by ring]
      exact hd j hjn
  have hfin := parityWords_finite (b := b) x₀ n
  calc factorCount W n = ((range (W.length + 1 - n)).image f).card := rfl
    _ ≤ ((range (W.length + 1 - n)).image g).card := card_image_le_of_determined _ _ _ hdet
    _ ≤ (range (b / 2) ×ˢ hfin.toFinset).card := by
        apply card_le_card
        intro p hp
        obtain ⟨i, -, rfl⟩ := mem_image.1 hp
        refine mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨y + i, rfl⟩
    _ = b / 2 * parityComplexity b x₀ n := by
        rw [card_product, card_range, parityComplexity, Set.ncard_eq_toFinset_card _ hfin]

/-- Lemma 11.1(c), second part, for every even `b` and every graph with the slopes of the digit
edges: the orbit points are states along the digit word. -/
theorem states_orbitWalk {V : Type*} (hb : b % 2 = 0) (hb0 : 0 < b)
    (G : SlopeGraph V (Fin b)) (hG : ∀ c, G.slope c = digitSlope c.val) (x₀ y L : ℕ) :
    G.States (fun c => digitTransl c.val) (orbitWalk hb0 x₀ y L)
      (fun i => ((lastDigitMap b)^[y + i] x₀ : ℚ)) := by
  intro i hi
  simp only [orbitWalk, List.getElem_ofFn, hG]
  rw [← Nat.add_assoc, Function.iterate_succ_apply', lastDigitMap_eq hb]

/-- The argument of Section 11.2 for any graph `G` with the slopes of the digit edges that satisfies
(II) and in which every block of the digit word of the orbit is a walk. If every block has at most
`M F(n)` factors of length `n`, the orbit is eventually periodic or `F(n)/n → ∞`. Theorem B is the
case of the digit graph with `F = P` and `M = b / 2`; Proposition 11.6 is the case of one vertex
with `F = P_b` and `M = 1`. -/
theorem tendsto_of_condII {V : Type*} (hb : b % 2 = 0) (hb0 : 0 < b) {x₀ : ℕ} (hx : 0 < x₀)
    (G : SlopeGraph V (Fin b)) (hG : ∀ c, G.slope c = digitSlope c.val)
    (hwalkG : ∀ y L, G.IsWalk (orbitWalk hb0 x₀ y L)) (hII : G.CondII)
    (F : ℕ → ℕ) {M : ℕ} (hM : 0 < M)
    (hF : ∀ y L n, factorCount (orbitWalk hb0 x₀ y L) n ≤ M * F n) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (F n : ℝ) / (n : ℝ)) atTop atTop := by
  set m := b / 2 with hmdef
  have hm : 0 < m := by omega
  set T := lastDigitMap b with hT
  set orb : ℕ → ℕ := fun t => T^[t] x₀ with horb
  by_contra hcon
  push Not at hcon
  obtain ⟨hnp, hnt⟩ := hcon
  have hinj : Function.Injective orb := by
    intro t t' h
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · exact absurd h (hnp t t' hlt)
    · exact heq
    · exact absurd h.symm (hnp t' t hgt)
  have hpos : ∀ t, 0 < orb t := by
    intro t
    induction t with
    | zero => simpa [horb] using hx
    | succ t ih =>
      simp only [horb, Function.iterate_succ_apply']
      exact lastDigitMap_pos hb ih
  have hstep : ∀ t, orb (t + 1) = T (orb t) := fun t => by
    simp only [horb, Function.iterate_succ_apply']
  -- a real `A > 0` with `F(n) < A n` for infinitely many `n`
  rw [tendsto_atTop] at hnt
  push Not at hnt
  obtain ⟨A₀, hA₀⟩ := hnt
  rw [Filter.frequently_atTop] at hA₀
  set A : ℝ := max A₀ 1 with hAdef
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- condition (II) with `A' = M A`, `B = m + 1`, `η = 1`
  obtain ⟨K, n₀, hK, hn₀, hall⟩ := hII (fun c => digitTransl c.val) ((M : ℝ) * A)
    ((m : ℝ) + 1) 1 (mul_pos (by exact_mod_cast hM) hA)
    (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) one_pos le_rfl
  obtain ⟨n, hn, hPn⟩ := hA₀ (max n₀ (x₀ + 1))
  have hn1 : 1 ≤ n := le_trans hn₀ (le_trans (le_max_left _ _) hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hPA : (F n : ℝ) < A * n := by
    have := (div_lt_iff₀ hnpos).1 hPn
    nlinarith [le_max_left A₀ 1]
  have hx₀n : x₀ < 2 ^ n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (show x₀ ≤ n by omega))
  -- the first time after which the orbit stays at or above `2 ^ n`
  have hfinite : {t | orb t < 2 ^ n}.Finite :=
    (Set.finite_Iio (2 ^ n)).preimage hinj.injOn
  obtain ⟨T₀, hT₀⟩ := hfinite.bddAbove
  have hex : ∃ y, ∀ t, y ≤ t → 2 ^ n ≤ orb t := by
    refine ⟨T₀ + 1, fun t ht => ?_⟩
    by_contra hlt
    have := hT₀ (show t ∈ {t | orb t < 2 ^ n} from not_le.1 hlt)
    omega
  classical
  set y := Nat.find hex with hydef
  have hy : ∀ t, y ≤ t → 2 ^ n ≤ orb t := Nat.find_spec hex
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy 0 (by omega)
    simp [horb] at this
    omega
  have hyprev : orb (y - 1) < 2 ^ n := by
    have hmin := Nat.find_min hex (show y - 1 < y by omega)
    push Not at hmin
    obtain ⟨t, ht, hlt⟩ := hmin
    have : t = y - 1 := by
      by_contra hne
      exact absurd (hy t (by omega)) (not_le.2 hlt)
    rwa [this] at hlt
  have hystart : orb y ≤ 2 ^ ((m + 1) * n) := by
    have e : orb y = T (orb (y - 1)) := by
      rw [← hstep, Nat.sub_add_cancel (by omega)]
    rw [e]
    calc T (orb (y - 1)) ≤ m * orb (y - 1) := lastDigitMap_le hb hb0 (hpos _)
      _ ≤ m * 2 ^ n := Nat.mul_le_mul_left _ hyprev.le
      _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (m * n) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.le_mul_of_pos_right _ (by omega)))
      _ = 2 ^ ((m + 1) * n) := by rw [← pow_add]; ring_nf
  -- the walk of the orbit from time `y`, of length `K n`
  set W := orbitWalk hb0 x₀ y (K * n) with hW
  have hWlen : W.length = K * n := by simp [hW, orbitWalk]
  have hwalk : G.IsWalk W := hwalkG y (K * n)
  have hstates : G.States (fun c => digitTransl c.val) W (fun i => (orb (y + i) : ℚ)) :=
    states_orbitWalk hb hb0 G hG x₀ y (K * n)
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℝ)) = ((2 ^ k : ℕ) : ℝ) := by
    intro k
    rw [Real.rpow_natCast]
    push_cast
    rfl
  have hlt := hall n (le_trans (le_max_left _ _) hn) W (fun i => (orb (y + i) : ℚ)) hWlen hwalk
    hstates ?_ ?_
  · have hfc : factorCount W n ≤ M * F n := hF y (K * n) n
    have hfcR : (factorCount W n : ℝ) ≤ (M : ℝ) * (F n : ℝ) := by
      exact_mod_cast hfc
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    nlinarith [mul_lt_mul_of_pos_left hPA hMR]
  · simp only [Nat.add_zero, Rat.cast_natCast, Nat.abs_cast]
    rw [show ((m : ℝ) + 1) * (n : ℝ) = (((m + 1) * n : ℕ) : ℝ) by push_cast; ring, hpow]
    exact_mod_cast hystart
  · intro i _
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_natCast, Nat.abs_cast, one_mul]
      rw [hpow]
      exact_mod_cast hy (y + i) (by omega)
    · simp only [Rat.den_natCast, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)

/-- Lemma 11.1(c), first part: the digit word of an orbit is a walk in the digit graph. -/
theorem isWalk_orbitWalk (hb : b % 4 = 2) (x₀ y L : ℕ) :
    (digitGraph b (half_pos_of_mod_four hb)).IsWalk (orbitWalk (by omega) x₀ y L) := by
  refine List.isChain_iff_getElem.2 fun i hi => ?_
  simp only [orbitWalk, List.getElem_ofFn]
  apply Fin.ext
  change lastDigitMap b ((lastDigitMap b)^[y + i] x₀ % b) % (b / 2) =
    (lastDigitMap b)^[y + (i + 1)] x₀ % b % (b / 2)
  rw [Nat.mod_mod_of_dvd _ (show b / 2 ∣ b from ⟨2, by omega⟩), ← Nat.add_assoc,
    Function.iterate_succ_apply', ← lastDigitMap_mod_half hb]

/-- The proof of Theorem B in Section 11.2, from condition (II) for the digit graph: an orbit of
`T_b` with a positive start is eventually periodic or has `P(n)/n → ∞`. -/
theorem theoremB_of_condII (hb : b % 4 = 2) {x₀ : ℕ} (hx : 0 < x₀)
    (hII : (digitGraph b (half_pos_of_mod_four hb)).CondII) :
    (∃ t t' : ℕ, t < t' ∧ (lastDigitMap b)^[t] x₀ = (lastDigitMap b)^[t'] x₀) ∨
      Tendsto (fun n : ℕ => (parityComplexity b x₀ n : ℝ) / (n : ℝ)) atTop atTop :=
  tendsto_of_condII (by omega) (by omega) hx _ (fun _ => rfl) (isWalk_orbitWalk hb x₀) hII _
    (half_pos_of_mod_four hb) (factorCount_orbitWalk_le hb x₀)

end TheoremB

end CycleProductsFactorComplexityAffineWalks
