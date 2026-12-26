/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.SyScale

/-!
# Periodic runs and boundary times (Lemmas 6.3 and 6.4)

Lemma 6.3(a) (`ScaleOK.run_identity`): in case (2) of Lemma 5.5, with `t = ρ_{y₁}`,
`Z = w[t, t + π)`, `Z° = w[ρ_q, ρ_q + π)` and `V = w[t, ρ_q)`,
`x_t = Q(Z) + M(V) (x_{ρ_q} - Q(Z°))`.

Lemma 6.3(b) (`ScaleOK.run_bound`), in an explicit form: `c (ρ_q - t) ≤ C + Λ X` with `X`
linear in `n`, `t` and `π`. No prime is singled out: every valuation `v_p(M(V))`, `p ∈ S`, is
bounded by `X`, and the linear growth (1.2) is used directly with the weights `λ`.

Lemma 6.4: the boundary times `t_0 = ρ_q(r_0)` and `t_{j+1} = ρ_q(nxt t_j)` (`FG.gt`), with
`t_j ≤ c_j k` as long as the earlier `t_{j'}` lie before `T - k` (`ScaleOK.gt_le_bnd`), and
`t_{j+1} - t_j > k / D^{β'}` when `t_j < T - k` (`ScaleOK.gt_succ_sub`). The existence of the next
long arc for large `i` is left to the assembly (Proposition 8.2), where it follows from `T / k → ∞`.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

open Finset

namespace FG

variable {E : Type v} [DecidableEq E]

/-- The boundary times of Lemma 6.4: `t_0` is the end of the run from the first marked
position, `t_{j+1}` the end of the run from `nxt t_j`. -/
def gt (w : List E) (k ℓ : ℕ) : ℕ → ℕ
  | 0 => runEnd w k ℓ (first w k)
  | j + 1 => runEnd w k ℓ (nxt w k (gt w k ℓ j))

variable {w : List E} {k ℓ : ℕ}

/-- Boundary times are marked positions. -/
theorem gt_marked (j : ℕ) : IsMarked w k (gt w k ℓ j) := by
  induction j with
  | zero => exact rho_marked first_spec.1 _
  | succ j ih =>
    refine rho_marked ?_ _
    by_cases h : gt w k ℓ j < w.length - k
    · exact (nxt_spec h).2.1
    · rwa [nxt_of_le (not_lt.1 h)]

/-- A boundary time before `T - k` carries a long arc. -/
theorem gt_long (j : ℕ) (h : gt w k ℓ j < w.length - k) : ¬ IsShort w k ℓ (gt w k ℓ j) := by
  have := runEnd_spec (w := w) (k := k) (ℓ := ℓ)
    (match j with | 0 => first w k | j + 1 => nxt w k (gt w k ℓ j))
  rcases j with _ | j
  · exact this.resolve_left (by simp only [gt] at h ⊢; omega)
  · exact this.resolve_left (by simp only [gt] at h ⊢; omega)

/-- `t_{j+1} ≥ nxt t_j`. -/
theorem nxt_le_gt_succ (j : ℕ) : nxt w k (gt w k ℓ j) ≤ gt w k ℓ (j + 1) :=
  rho_mono _ (Nat.zero_le _)

end FG

namespace SlopeGraph

variable {V : Type u} {E : Type v} [DecidableEq E] {G : SlopeGraph.{u, v} V E} {wv : V}
  {b : E → ℚ} {B B₁ η : ℝ} {h β β' L D : ℕ} {W : List E} {x : ℕ → ℚ} {n k ℓ : ℕ}
  {S : Finset ℕ} {lam : ℕ → ℝ} {cg Cg : ℝ}

open FG

/-- The facts on a run in case (2) used in Lemmas 6.3 and 6.5: `1 ≤ π ≤ βℓ`,
`t ≤ ρ_0 + (β - 1)ℓ`, `t + π ≤ ρ_q`, `ρ_q + π ≤ T`, and the period `π` on `[t, ρ_q + π)`. -/
theorem ScaleOK.run_periodic (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {ρ0 : ℕ}
    (hm : IsMarked W k ρ0) (hrep : Rep W k ℓ ρ0) :
    1 ≤ runPer W k ℓ ρ0 ∧ runPer W k ℓ ρ0 ≤ β * ℓ ∧
      runStart W k ℓ ρ0 ≤ ρ0 + (β - 1) * ℓ ∧
      runStart W k ℓ ρ0 + runPer W k ℓ ρ0 ≤ runEnd W k ℓ ρ0 ∧
      runEnd W k ℓ ρ0 + runPer W k ℓ ρ0 ≤ W.length ∧
      PeriodOn W (runPer W k ℓ ρ0) (runStart W k ℓ ρ0) (runEnd W k ℓ ρ0 + runPer W k ℓ ρ0) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := run_rep hm hs.k_lt.le hs.marks_le hs.two_βℓ hrep
  obtain ⟨h2q, h12, -, -, -⟩ := runY_spec hrep
  have hmono : rho W k ρ0 (runY1 W k ℓ ρ0) ≤ rho W k ρ0 (runY2 W k ℓ ρ0) := rho_mono _ h12.le
  have hq : rho W k ρ0 (runY2 W k ℓ ρ0) ≤ runEnd W k ℓ ρ0 := rho_mono _ h2q
  have hre : runEnd W k ℓ ρ0 ≤ W.length - k := runEnd_le hm.1
  have hβℓ : β * ℓ ≤ k := by nlinarith [hs.two_βℓ]
  refine ⟨h1, h2, h3, ?_, by have := hs.k_lt; omega, h5⟩
  unfold runPer runStart
  omega

/-- Lemma 6.3(a): `M(Z) ≠ 1` and `x_t = Q(Z) + M(V) (x_{ρ_q} - Q(Z°))`. -/
theorem ScaleOK.run_identity (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) {ρ0 : ℕ} (hm : IsMarked W k ρ0)
    (hrep : Rep W k ℓ ρ0) :
    G.invSlope ((W.drop (runStart W k ℓ ρ0)).take (runPer W k ℓ ρ0)) ≠ 1 ∧
      x (runStart W k ℓ ρ0) =
        G.anchor b ((W.drop (runStart W k ℓ ρ0)).take (runPer W k ℓ ρ0)) +
          G.invSlope ((W.drop (runStart W k ℓ ρ0)).take (runEnd W k ℓ ρ0 - runStart W k ℓ ρ0)) *
            (x (runEnd W k ℓ ρ0) -
              G.anchor b ((W.drop (runEnd W k ℓ ρ0)).take (runPer W k ℓ ρ0))) := by
  obtain ⟨hπ1, -, -, htπ, hreT, hper⟩ := hs.run_periodic hm hrep
  set t := runStart W k ℓ ρ0
  set re := runEnd W k ℓ ρ0
  set π := runPer W k ℓ ρ0
  set Z := (W.drop t).take π with hZdef
  have hLπ : t + (re - t) + π ≤ re + π := by omega
  have hV := hper.take_eq_flatten (by omega) (re - t) hLπ
  have hZo := hper.take_drop_rotate (by omega) hLπ
  rw [show t + (re - t) = re by omega] at hZo
  -- `Z Z` is a factor of `W`, hence a walk; `Z` lies in the component
  have hZZ : (W.drop t).take (π + π) = Z ++ Z := by
    rw [hper.take_eq_append (by omega) (by omega), show π + π - π = π by omega]
  have hwalk : G.IsWalk (Z ++ Z) := by
    rw [← hZZ]; exact (hs.isWalk.drop t).take _
  have hcomp : ∀ e ∈ Z, G.InComp wv e := fun e he =>
    hs.inComp e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  have hZne : Z ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [hZdef, List.length_take, List.length_drop, List.length_nil] at this
    omega
  have hM1 : G.invSlope Z ≠ 1 := invSlope_ne_one hg.cg_pos hg.lin hZne hwalk hcomp
  refine ⟨hM1, ?_⟩
  have hx := hs.states.eq_branch (re - t) t (by omega)
  rw [show t + (re - t) = re by omega] at hx
  rw [hx]
  obtain ⟨Z', Z'', hZs, e', e''⟩ : ∃ Z' Z'', Z = Z' ++ Z'' ∧ Z' = Z.take ((re - t) % π) ∧
      Z'' = Z.drop ((re - t) % π) := ⟨_, _, (List.take_append_drop _ _).symm, rfl, rfl⟩
  rw [← hZdef] at hV hZo
  rw [hV, hZo, ← e', ← e'', hZs]
  rw [hZs] at hM1
  exact branch_rotate hM1 _ _

/-- The valuation bound in Lemma 6.3(b): for `y ≠ 0` with `H(y) ≤ 2^r`, `v_p(y) ≤ r`. -/
theorem padicValRat_le_of_height {p : ℕ} (hp : p.Prime) {y : ℚ} (hy : y ≠ 0) {r : ℝ}
    (h : (height y : ℝ) ≤ (2 : ℝ) ^ r) : ((padicValRat p y : ℤ) : ℝ) ≤ r :=
  le_trans (le_abs_self _) (abs_padicValRat_le_of_height_le hp hy h)

/-- Lemma 6.3(b), explicit form: in case (2), with `t = ρ_{y₁}` and `π`,
`c (ρ_q - t) ≤ C + Λ (4 + (2B + B₁) n + log₂ h · (2t + 4π))`, where `Λ = ∑_{p ∈ S} λ_p`. -/
theorem ScaleOK.run_bound (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB₁ : 0 ≤ B₁) {ρ0 : ℕ}
    (hm : IsMarked W k ρ0) (hrep : Rep W k ℓ ρ0) :
    cg * ((runEnd W k ℓ ρ0 - runStart W k ℓ ρ0 : ℕ) : ℝ) ≤
      Cg + (∑ p ∈ S, lam p) * (4 + (2 * B + B₁) * n +
        hlog h * (2 * (runStart W k ℓ ρ0 : ℝ) + 4 * (runPer W k ℓ ρ0 : ℝ))) := by
  obtain ⟨hπ1, hπβ, -, htπ, hreT, -⟩ := hs.run_periodic hm hrep
  obtain ⟨-, hid⟩ := hs.run_identity hg hm hrep
  set t := runStart W k ℓ ρ0
  set re := runEnd W k ℓ ρ0
  set π := runPer W k ℓ ρ0
  set Z := (W.drop t).take π
  set Zo := (W.drop re).take π
  set Vw := (W.drop t).take (re - t)
  have hZl : Z.length ≤ β * ℓ := by simp [Z]; omega
  have hZol : Zo.length ≤ β * ℓ := by simp [Zo]; omega
  have hd1 := hs.x_ne_anchor hg hZl (s := t) (by omega)
  have hd2 := hs.x_ne_anchor hg hZol (s := re) (by omega)
  have hMV : G.invSlope Vw = (x t - G.anchor b Z) / (x re - G.anchor b Zo) := by
    rw [eq_div_iff hd2]; linarith
  have hMV0 : G.invSlope Vw ≠ 0 := (G.invSlope_pos Vw).ne'
  -- the exponent bounds
  set r₁ : ℝ := 3 + (B + B₁) * n + hlog h * (2 * t + 2 * π)
  set r₂ : ℝ := 1 + B * n + hlog h * (2 * π)
  have hQ : ∀ Y : List E, Y.length ≤ π →
      (height (G.anchor b Y) : ℝ) ≤ (2 : ℝ) ^ (1 + hlog h * (2 * π)) := by
    intro Y hY
    have h1 := height_anchor_le hg.hh Y
    have h2 : h ^ (2 * Y.length) ≤ h ^ (2 * π) := Nat.pow_le_pow_right hg.one_le_h (by omega)
    have h3 : (height (G.anchor b Y) : ℝ) ≤ 2 * (h : ℝ) ^ (2 * π) := by
      have : height (G.anchor b Y) ≤ 2 * h ^ (2 * π) := le_trans h1 (by omega)
      exact_mod_cast this
    rw [pow_eq_two_rpow hg.one_le_h] at h3
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    push_cast at h3
    exact h3
  have hb1 : (height (x t - G.anchor b Z) : ℝ) ≤ (2 : ℝ) ^ r₁ := by
    have h1 : (height (x t - G.anchor b Z) : ℝ) ≤
        2 * (height (x t) : ℝ) * (height (G.anchor b Z) : ℝ) := by
      exact_mod_cast height_sub_le _ _
    have h2 := hs.height_x hg hB₁ (s := t) (by omega)
    have h3 := hQ Z (by simp [Z])
    have e : (2 : ℝ) ^ r₁ = 2 * (2 : ℝ) ^ (1 + (B + B₁) * n + hlog h * (2 * t)) *
        (2 : ℝ) ^ (1 + hlog h * (2 * π)) := by
      rw [show r₁ = 1 + (1 + (B + B₁) * n + hlog h * (2 * t)) + (1 + hlog h * (2 * π)) by
        simp only [r₁]; ring, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_one]
    rw [e]
    have : (0 : ℝ) ≤ height (x t) := by positivity
    have : (0 : ℝ) ≤ height (G.anchor b Z) := by positivity
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (1 + hlog h * (2 * π)) := by positivity
    calc (height (x t - G.anchor b Z) : ℝ) ≤ _ := h1
      _ ≤ 2 * (2 : ℝ) ^ (1 + (B + B₁) * n + hlog h * (2 * t)) *
          (2 : ℝ) ^ (1 + hlog h * (2 * π)) := by gcongr
  have hb2 : (((x re - G.anchor b Zo).den : ℕ) : ℝ) ≤ (2 : ℝ) ^ r₂ := by
    have h1 : (((x re - G.anchor b Zo).den : ℕ) : ℝ) ≤
        ((x re).den : ℝ) * ((G.anchor b Zo).den : ℝ) := by exact_mod_cast den_sub_le _ _
    have h2 := (hs.R2 re (by omega)).2
    have h3 : ((G.anchor b Zo).den : ℝ) ≤ (2 : ℝ) ^ (1 + hlog h * (2 * π)) :=
      le_trans (by exact_mod_cast den_le_height _) (hQ Zo (by simp [Zo]))
    have e : (2 : ℝ) ^ r₂ = (2 : ℝ) ^ (B * n) * (2 : ℝ) ^ (1 + hlog h * (2 * π)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; simp only [r₂]; ring
    rw [e]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul h2 h3 (by positivity) (by positivity)
  have hvp : ∀ p ∈ S, ((padicValRat p (G.invSlope Vw) : ℤ) : ℝ) ≤ r₁ + r₂ := by
    intro p hp
    have hpp := hg.primes p hp
    have : Fact p.Prime := ⟨hpp⟩
    rw [hMV, padicValRat.div hd1 hd2]
    push_cast
    have e1 := padicValRat_le_of_height hpp hd1 hb1
    have e2 := neg_le_padicValRat_of_den_le hpp hd2 hb2
    linarith
  have hlin := hg.lin Vw ((hs.isWalk.drop t).take _) fun e he =>
    hs.inComp e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  have hlen : Vw.length = re - t := by simp [Vw]; omega
  have hsum : ∑ p ∈ S, lam p * ((padicValRat p ((Vw.map G.slope).prod)⁻¹ : ℤ) : ℝ) ≤
      ∑ p ∈ S, lam p * (r₁ + r₂) :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hvp p hp) (hg.lam_nonneg p hp)
  rw [← sum_mul] at hsum
  rw [hlen] at hlin
  have : r₁ + r₂ = 4 + (2 * B + B₁) * n + hlog h * (2 * t + 4 * π) := by
    simp only [r₁, r₂]; ring
  rw [this] at hsum
  change cg * ((re - t : ℕ) : ℝ) - Cg ≤ _ at hlin
  linarith

/-- The two constants of the run bound: `a₁ = c + 2Λ log₂ h`. -/
noncomputable def runA1 (cg Λ : ℝ) (h : ℕ) : ℝ := cg + 2 * Λ * hlog h

/-- The two constants of the run bound: `a₂ = a₁ + Λ (4B + 2B₁ + 4 log₂ h) + max(C, 0) + 4Λ`. -/
noncomputable def runA2 (cg Cg Λ B B₁ : ℝ) (h : ℕ) : ℝ :=
  runA1 cg Λ h + Λ * (4 * B + 2 * B₁ + 4 * hlog h) + max Cg 0 + 4 * Λ

/-- Lemma 6.3(b) as used in Lemma 6.4: for a run from a marked position `ρ_0`,
`c ρ_q ≤ a₁ ρ_0 + a₂ k` (in both cases of Lemma 5.5). -/
theorem ScaleOK.runEnd_bound (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) {ρ0 : ℕ}
    (hm : IsMarked W k ρ0) :
    cg * (runEnd W k ℓ ρ0 : ℝ) ≤
      runA1 cg (∑ p ∈ S, lam p) h * ρ0 + runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h * k := by
  set Λ := ∑ p ∈ S, lam p
  have hΛ : 0 ≤ Λ := sum_nonneg hg.lam_nonneg
  have hh1 := hlog_nonneg hg.one_le_h
  have hcg := hg.cg_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hs.one_le_k
  have hβℓ : β * ℓ ≤ k := by nlinarith [hs.two_βℓ]
  have hβℓ' : (β - 1) * ℓ ≤ k := le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hβℓ
  have hA1 : cg ≤ runA1 cg Λ h := by unfold runA1; nlinarith
  have hA2 : runA1 cg Λ h ≤ runA2 cg Cg Λ B B₁ h := by
    unfold runA2
    have : 0 ≤ Λ * (4 * B + 2 * B₁ + 4 * hlog h) := by positivity
    have : 0 ≤ max Cg 0 := le_max_right _ _
    linarith
  have hρ0 : (0 : ℝ) ≤ ρ0 := by positivity
  by_cases hrep : Rep W k ℓ ρ0
  · obtain ⟨-, hπβ, ht, htπ, -, -⟩ := hs.run_periodic hm hrep
    have hb := hs.run_bound hg hB₁ hm hrep
    set t := runStart W k ℓ ρ0
    set π := runPer W k ℓ ρ0
    have htr : (t : ℝ) ≤ ρ0 + k := by exact_mod_cast (show t ≤ ρ0 + k by omega)
    have hπr : (π : ℝ) ≤ k := by exact_mod_cast (show π ≤ k by omega)
    have hnr : (n : ℝ) ≤ 2 * k := by exact_mod_cast hs.n_le
    have hsplit : (runEnd W k ℓ ρ0 : ℝ) = t + ((runEnd W k ℓ ρ0 - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; ring
    rw [hsplit, mul_add]
    have e1 : Λ * ((2 * B + B₁) * n) ≤ Λ * ((4 * B + 2 * B₁) * k) := by
      apply mul_le_mul_of_nonneg_left _ hΛ; nlinarith
    have e2 : Λ * (hlog h * (4 * π)) ≤ Λ * (hlog h * (4 * k)) := by
      apply mul_le_mul_of_nonneg_left _ hΛ; nlinarith
    have e3 : runA1 cg Λ h * t ≤ runA1 cg Λ h * (ρ0 + k) :=
      mul_le_mul_of_nonneg_left htr (by linarith)
    have e4 : Cg + 4 * Λ ≤ (max Cg 0 + 4 * Λ) * k := by
      have : Cg ≤ max Cg 0 := le_max_left _ _
      have : 0 ≤ max Cg 0 + 4 * Λ := by have := le_max_right Cg 0; linarith
      nlinarith
    have expand : Cg + Λ * (4 + (2 * B + B₁) * n + hlog h * (2 * t + 4 * π)) =
        (Cg + 4 * Λ) + Λ * ((2 * B + B₁) * n) + 2 * Λ * hlog h * t +
          Λ * (hlog h * (4 * π)) := by ring
    rw [expand] at hb
    have : runA1 cg Λ h * t = cg * t + 2 * Λ * hlog h * t := by unfold runA1; ring
    have : runA2 cg Cg Λ B B₁ h * k = runA1 cg Λ h * k + Λ * ((4 * B + 2 * B₁) * k) +
        Λ * (hlog h * (4 * k)) + (max Cg 0 + 4 * Λ) * k := by unfold runA2; ring
    linarith
  · have h1 := runEnd_le_of_noRep hm hs.k_lt.le hs.marks_le hrep
    have h2 : (runEnd W k ℓ ρ0 : ℝ) ≤ ρ0 + k := by exact_mod_cast (show _ ≤ ρ0 + k by omega)
    have : cg * (runEnd W k ℓ ρ0 : ℝ) ≤ cg * ρ0 + cg * k := by nlinarith
    have : cg * (ρ0 : ℝ) ≤ runA1 cg Λ h * ρ0 := mul_le_mul_of_nonneg_right hA1 hρ0
    have : cg * (k : ℝ) ≤ runA2 cg Cg Λ B B₁ h * k :=
      mul_le_mul_of_nonneg_right (le_trans hA1 hA2) (by positivity)
    linarith

/-- The constants `c_j` of Lemma 6.4: `c_0 = (a₁ L + a₂) / c` and
`c_{j+1} = (a₁ (c_j + L) + a₂) / c`. -/
noncomputable def bnd (a₁ a₂ cg : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => (a₁ * L + a₂) / cg
  | j + 1 => (a₁ * (bnd a₁ a₂ cg L j + L) + a₂) / cg

/-- The constants `c_j` are nonnegative. -/
theorem bnd_nonneg {a₁ a₂ cg : ℝ} {L : ℕ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (hc : 0 < cg) :
    ∀ j, 0 ≤ bnd a₁ a₂ cg L j
  | 0 => by unfold bnd; positivity
  | j + 1 => by
    have := bnd_nonneg (L := L) h1 h2 hc j
    unfold bnd; positivity

/-- The constants `c_j` increase (as `a₁ ≥ c`). -/
theorem bnd_mono {a₁ a₂ cg : ℝ} {L : ℕ} (h1 : cg ≤ a₁) (h2 : 0 ≤ a₂) (hc : 0 < cg) :
    Monotone (bnd a₁ a₂ cg L) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have h0 := bnd_nonneg (le_trans hc.le h1) h2 hc (L := L) j
  show bnd a₁ a₂ cg L j ≤ (a₁ * (bnd a₁ a₂ cg L j + L) + a₂) / cg
  rw [le_div_iff₀ hc]
  have : (0 : ℝ) ≤ L := by positivity
  nlinarith

/-- Lemma 6.4, the bound `t_j ≤ c_j k`, valid as long as `t_0, …, t_{j-1}` lie before
`T - k` (so that the groups before `t_j` are defined). -/
theorem ScaleOK.gt_le_bnd (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ)
    (hg : GlobalOK G wv b S lam cg Cg h) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) :
    ∀ j, (∀ j' < j, gt W k ℓ j' < W.length - k) →
      (gt W k ℓ j : ℝ) ≤ bnd (runA1 cg (∑ p ∈ S, lam p) h)
        (runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h) cg L j * k := by
  set a₁ := runA1 cg (∑ p ∈ S, lam p) h
  set a₂ := runA2 cg Cg (∑ p ∈ S, lam p) B B₁ h
  have hcg := hg.cg_pos
  have hΛ : 0 ≤ ∑ p ∈ S, lam p := sum_nonneg hg.lam_nonneg
  have ha1 : 0 ≤ a₁ := by
    have := hlog_nonneg hg.one_le_h; simp only [a₁, runA1]; positivity
  have hkT := hs.k_lt.le
  have hfacs : ((facs W k).card : ℝ) ≤ L * k := by exact_mod_cast hs.facs_le
  intro j
  induction j with
  | zero =>
    intro _
    have h1 := hs.runEnd_bound hg hB hB₁ (ρ0 := first W k) first_spec.1
    have h2 : (first W k : ℝ) ≤ L * k := by
      have := first_lt (w := W) hs.one_le_k hkT
      have : (first W k : ℝ) ≤ (facs W k).card := by exact_mod_cast this.le
      linarith
    show (runEnd W k ℓ (first W k) : ℝ) ≤ (a₁ * L + a₂) / cg * k
    rw [div_mul_eq_mul_div, le_div_iff₀ hcg]
    have : a₁ * (first W k : ℝ) ≤ a₁ * (L * k) := mul_le_mul_of_nonneg_left h2 ha1
    nlinarith
  | succ j ih =>
    intro hlt
    have ihj := ih fun j' hj' => hlt j' (by omega)
    have hj := hlt j (by omega)
    have hnm := (nxt_spec hj).2.1
    have h1 := hs.runEnd_bound hg hB hB₁ hnm
    have h2 : (nxt W k (gt W k ℓ j) : ℝ) ≤ (bnd a₁ a₂ cg L j + L) * k := by
      have := nxt_sub_le hs.one_le_k hkT hj
      have h3 : (nxt W k (gt W k ℓ j) : ℝ) ≤ gt W k ℓ j + (facs W k).card := by
        exact_mod_cast (show nxt W k (gt W k ℓ j) ≤ gt W k ℓ j + (facs W k).card by omega)
      nlinarith
    show (runEnd W k ℓ (nxt W k (gt W k ℓ j)) : ℝ) ≤
      (a₁ * (bnd a₁ a₂ cg L j + L) + a₂) / cg * k
    rw [div_mul_eq_mul_div, le_div_iff₀ hcg]
    have : a₁ * (nxt W k (gt W k ℓ j) : ℝ) ≤ a₁ * ((bnd a₁ a₂ cg L j + L) * k) :=
      mul_le_mul_of_nonneg_left h2 ha1
    nlinarith

/-- Lemma 6.4, the gaps: a boundary time `t_j < T - k` starts a long arc, so
`k < (t_{j+1} - t_j) D^{β'}`. -/
theorem ScaleOK.gt_succ_sub (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) {j : ℕ}
    (hj : gt W k ℓ j < W.length - k) :
    k < (gt W k ℓ (j + 1) - gt W k ℓ j) * D ^ β' := by
  have hl := gt_long j hj
  rcases hs.gap _ (gt_marked j) hj with h | h
  · exact absurd h hl
  · have := nxt_le_gt_succ (w := W) (k := k) (ℓ := ℓ) j
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by omega))

/-- Lemma 6.4, the lower bound behind (S4): `j k ≤ t_j D^{β'}` while the earlier boundary times
lie before `T - k`. -/
theorem ScaleOK.mul_le_gt (hs : ScaleOK G wv b B B₁ η h β β' L D W x n k ℓ) :
    ∀ j, (∀ j' < j, gt W k ℓ j' < W.length - k) → j * k ≤ gt W k ℓ j * D ^ β'
  | 0, _ => by simp
  | j + 1, hlt => by
    have ih := hs.mul_le_gt j fun j' hj' => hlt j' (by omega)
    have h1 := hs.gt_succ_sub (hlt j (by omega))
    have h2 : gt W k ℓ j ≤ gt W k ℓ (j + 1) :=
      le_trans (le_nxt _) (nxt_le_gt_succ (w := W) (k := k) (ℓ := ℓ) j)
    have : (gt W k ℓ (j + 1) - gt W k ℓ j) * D ^ β' + gt W k ℓ j * D ^ β' =
        gt W k ℓ (j + 1) * D ^ β' := by
      rw [← Nat.add_mul, Nat.sub_add_cancel h2]
    nlinarith

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
