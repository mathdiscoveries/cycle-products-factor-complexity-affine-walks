/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.NsBasis

/-!
# The leading class (Sections 9.1 and 9.5: (E1), (9.2), Lemma 9.9)

Along `𝓤`, the indices `φ_j(i)` and `ψ_j(i)` are `𝓤`-almost always equal to fixed values
`φb j`, `ψb j` (this is (E1)). The real gap (S3) gives (9.2) for the rates. For an adapted basis
(`Adapted`) we form the coefficient families `J N b` of Section 9.5 and prove Lemma 9.9: the
identity (a), and in place of (b) the statement used later: for the column `b_*` the part of
`J N b_*` other than `d_{0 b_*}` only involves exponents of rate at most `ρ_max - η`, where
`ρ_max` is the rate of `d_{0 b_*}`; the choice of the greatest class itself is made later
(Section 9.7), once the cut-off `N` is fixed.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

namespace Ns

open Filter Finset

variable {S : Finset ℕ} {sys : System S}

/-- A sequence with finitely many values takes one of them `𝓤`-almost always ((E1)). -/
theorem exists_ev_eq {n : ℕ} (f : ℕ → Fin n) : ∃ ι, ∀ᶠ i in 𝓤, f i = ι := by
  obtain ⟨ι, -, h⟩ := exists_mem_eventually (s := Finset.univ) (P := fun ι i => f i = ι)
    (Eventually.of_forall fun i => ⟨f i, Finset.mem_univ _, rfl⟩)
  exact ⟨ι, h⟩

variable (sys) in
/-- The value `φ_j` of (E1). -/
noncomputable def φb (j : ℕ) : Fin (sys.m + 1) := (exists_ev_eq fun i => sys.φ i j).choose

variable (sys) in
/-- The value `ψ_j` of (E1). -/
noncomputable def ψb (j : ℕ) : Fin (sys.m + 1) := (exists_ev_eq fun i => sys.ψ i j).choose

/-- (E1): `φ_j(i) = φb j` for `𝓤`-almost every `i`. -/
theorem ev_φb (j : ℕ) : ∀ᶠ i in 𝓤, sys.φ i j = φb sys j :=
  (exists_ev_eq fun i => sys.φ i j).choose_spec

/-- (E1): `ψ_j(i) = ψb j` for `𝓤`-almost every `i`. -/
theorem ev_ψb (j : ℕ) : ∀ᶠ i in 𝓤, sys.ψ i j = ψb sys j :=
  (exists_ev_eq fun i => sys.ψ i j).choose_spec

/-- The exponent of the monomial `M_j`. -/
noncomputable def δe (j : ℕ) : ℕ →₀ ℤ := Finsupp.single j 1

/-- The monomial with exponent `δ_j` is `M_j` `𝓤`-almost always (the truncation is harmless). -/
theorem ev_mon_δe (j : ℕ) : ∀ᶠ i in 𝓤, mon sys (δe j) i = sys.M i j := by
  refine (ev_Mt_eq (sys := sys) j).mono fun i h => ?_
  rw [δe, mon_single, zpow_one, h]

/-- A coordinate that is `𝓤`-almost always nonzero has a rate. -/
theorem Gd_Y {ι : Fin (sys.m + 1)} (h : ∀ᶠ i in 𝓤, sys.Y i ι ≠ 0) :
    Gd sys (fun i => sys.Y i ι) := ⟨HB_Y ι, h⟩

/-- `Y_0` has a rate (it never vanishes). -/
theorem Gd_Y0 : Gd sys (fun i => sys.Y i 0) :=
  Gd_Y (Eventually.of_forall fun i => sys.Y_zero_ne i)

/-- From (S3): if `Y` is `𝓤`-almost always nonzero and, for every `ε > 0`,
`|M Y| ≤ 2^{(-η+ε)k} |Y_0|` holds `𝓤`-almost always, then `ρ(M) + α ≤ α_0 - η`. -/
theorem gap_of_S3 {g : ℕ →₀ ℤ} {ι : Fin (sys.m + 1)} (hY : ∀ᶠ i in 𝓤, sys.Y i ι ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in 𝓤, |((mon sys g i * sys.Y i ι : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ ((-sys.η + ε) * (sys.k i : ℝ)) * |((sys.Y i 0 : ℚ) : ℝ)|) :
    ρ sys g + α sys ι ≤ α sys 0 - sys.η := by
  have hgd := (Gd_mon (sys := sys) g).mul (Gd_Y hY)
  have hmul : rate sys (mon sys g * fun i => sys.Y i ι) = ρ sys g + α sys ι :=
    rate_mul (Gd_mon g) (Gd_Y hY)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := rate_le hgd Gd_Y0 one_pos ((h ε hε).mono fun i hi => by
    rw [one_mul]
    exact hi)
  rw [hmul] at this
  have h0 : rate sys (fun i => sys.Y i 0) = α sys 0 := rfl
  linarith

/-- (9.2), first part: `ρ(M_j) + α_{φ_j} ≤ α_0 - η` when `Y_{φ_j} ≠ 0`. -/
theorem gap_φ (j : ℕ) (hY : ∀ᶠ i in 𝓤, sys.Y i (φb sys j) ≠ 0) :
    ρ sys (δe j) + α sys (φb sys j) ≤ α sys 0 - sys.η := by
  refine gap_of_S3 hY fun ε hε => ?_
  refine ((ev_of_atTop (sys.S3 j ε hε)).and
    ((ev_φb (sys := sys) j).and (ev_mon_δe (sys := sys) j))).mono
    fun i ⟨h1, h2, h3⟩ => ?_
  rw [h3, ← h2]
  exact h1.1

/-- (9.2), second part: `ρ(M_{j+1}) + α_{ψ_j} ≤ α_0 - η` when `Y_{ψ_j} ≠ 0`. -/
theorem gap_ψ (j : ℕ) (hY : ∀ᶠ i in 𝓤, sys.Y i (ψb sys j) ≠ 0) :
    ρ sys (δe (j + 1)) + α sys (ψb sys j) ≤ α sys 0 - sys.η := by
  refine gap_of_S3 hY fun ε hε => ?_
  refine ((ev_of_atTop (sys.S3 j ε hε)).and
    ((ev_ψb (sys := sys) j).and (ev_mon_δe (sys := sys) (j + 1)))).mono
    fun i ⟨h1, h2, h3⟩ => ?_
  rw [h3, ← h2]
  exact h1.2

variable (sys) in
/-- The coefficient family of
`J_{N b} = d_{0 b} - ∑_{j<N} M_j d_{φ_j b} + ∑_{j<N} M_{j+1} d_{ψ_j b}`
(Section 9.5). -/
noncomputable def Jf (A : Adapted sys) (N : ℕ) (b : Fin A.r) : Fm :=
  A.d 0 b - ∑ j ∈ range N, shift (δe j) (A.d (φb sys j) b) +
    ∑ j ∈ range N, shift (δe (j + 1)) (A.d (ψb sys j) b)

/-- Lemma 9.9(a): `∑_b J_{N b} Z_b = D M_N ξ_N`, from (S1) multiplied by `D`. -/
theorem Jf_rel (A : Adapted sys) (N : ℕ) :
    ∀ᶠ i in 𝓤, ∑ b, evF sys (Jf sys A N b) i * sys.Y i (A.idx b) =
      evF sys A.D i * (sys.M i N * sys.ξ i N) := by
  have hN := ev_of_atTop (sys.tendsto_N.eventually_ge_atTop N)
  have hφψ : ∀ᶠ i in 𝓤, ∀ j ∈ range N, sys.φ i j = φb sys j ∧ sys.ψ i j = ψb sys j :=
    (eventually_all_finset _).2 fun j _ => (ev_φb j).and (ev_ψb j)
  have hmon : ∀ᶠ i in 𝓤, ∀ j ∈ range (N + 1), mon sys (δe j) i = sys.M i j :=
    (eventually_all_finset _).2 fun j _ => ev_mon_δe j
  have hrel := (eventually_all (ι := Fin (sys.m + 1))).2 A.rel
  refine (hN.and (hφψ.and (hmon.and hrel))).mono fun i ⟨hNi, hφψi, hmoni, hreli⟩ => ?_
  have hS1 := sys.S1 i N hNi
  have hJ : ∀ b, evF sys (Jf sys A N b) i = evF sys (A.d 0 b) i -
      ∑ j ∈ range N, sys.M i j * evF sys (A.d (φb sys j) b) i +
      ∑ j ∈ range N, sys.M i (j + 1) * evF sys (A.d (ψb sys j) b) i := by
    intro b
    rw [Jf, evF_add, evF_sub, evF_sum, evF_sum]
    have e1 : ∑ j ∈ range N, evF sys (shift (δe j) (A.d (φb sys j) b)) i =
        ∑ j ∈ range N, sys.M i j * evF sys (A.d (φb sys j) b) i :=
      Finset.sum_congr rfl fun j hj => by
        rw [evF_shift, hmoni j (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))]
    have e2 : ∑ j ∈ range N, evF sys (shift (δe (j + 1)) (A.d (ψb sys j) b)) i =
        ∑ j ∈ range N, sys.M i (j + 1) * evF sys (A.d (ψb sys j) b) i :=
      Finset.sum_congr rfl fun j hj => by
        rw [evF_shift, hmoni (j + 1)
          (Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))]
    rw [e1, e2]
  simp only [hJ, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul]
  have hB : ∀ (u : ℕ → ℚ) (φ' : ℕ → Fin (sys.m + 1)),
      ∑ x, ∑ j ∈ range N, u j * evF sys (A.d (φ' j) x) i * sys.Y i (A.idx x) =
        ∑ j ∈ range N, u j * (evF sys A.D i * sys.Y i (φ' j)) := by
    intro u φ'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hreli, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hB (fun j => sys.M i j) (φb sys), hB (fun j => sys.M i (j + 1)) (ψb sys), ← hreli 0]
  rw [← hS1]
  have h1 : ∑ j ∈ range N, sys.M i j * (evF sys A.D i * sys.Y i (φb sys j)) =
      evF sys A.D i * ∑ j ∈ range N, sys.M i j * sys.Y i (sys.φ i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(hφψi j hj).1]
    ring
  have h2 : ∑ j ∈ range N, sys.M i (j + 1) * (evF sys A.D i * sys.Y i (ψb sys j)) =
      evF sys A.D i * ∑ j ∈ range N, sys.M i (j + 1) * sys.Y i (sys.ψ i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(hφψi j hj).2]
    ring
  rw [h1, h2]
  ring

/-- The choice of `b_*` in Lemma 9.9(b): one term of `D Y_0 = ∑_b d_{0 b} Z_b` dominates
`𝓤`-almost always. -/
theorem exists_bstar (A : Adapted sys) : ∃ b, ∀ᶠ i in 𝓤,
    |evF sys A.D i * sys.Y i 0| ≤ (A.r : ℚ) * |evF sys (A.d 0 b) i * sys.Y i (A.idx b)| := by
  have hne : ∀ᶠ i in 𝓤, ∑ b, evF sys (A.d 0 b) i * sys.Y i (A.idx b) ≠ 0 :=
    ((A.rel 0).and A.D_gd.2).mono fun i ⟨h1, h2⟩ => by
      rw [← h1]
      exact mul_ne_zero h2 (sys.Y_zero_ne i)
  obtain ⟨b, -, hb⟩ := exists_dom_term Finset.univ
    (fun b i => evF sys (A.d 0 b) i * sys.Y i (A.idx b)) hne
  refine ⟨b, ((A.rel 0).and hb).mono fun i ⟨h1, h2⟩ => ?_⟩
  rw [h1]
  simpa using h2

/-- Lemma 9.9(b), in the form used later. For `b_*` as in `exists_bstar`, `d_{0 b_*} ≠ 0`; its
rate `ρ_max` is the largest `ρ` of its (reduced) exponents and is attained; (9.5) holds; and for
every cut-off `N`, every exponent of `J_{N b_*} - d_{0 b_*}` has rate at most `ρ_max - η`. -/
theorem lead (hSU : SUnitFiniteness) (hST : SchlickeweiSubspace) (hS : ∀ p ∈ S, p.Prime)
    (A : Adapted sys) {b : Fin A.r} (hb : ∀ᶠ i in 𝓤,
      |evF sys A.D i * sys.Y i 0| ≤ (A.r : ℚ) * |evF sys (A.d 0 b) i * sys.Y i (A.idx b)|) :
    A.d 0 b ≠ 0 ∧ (∀ g ∈ (A.d 0 b).support, ρ sys g ≤ rate sys (evF sys (A.d 0 b))) ∧
      (∃ g ∈ (A.d 0 b).support, ρ sys g = rate sys (evF sys (A.d 0 b))) ∧
      ∀ N, ∀ g ∈ (Jf sys A N b - A.d 0 b).support,
        ρ sys g ≤ rate sys (evF sys (A.d 0 b)) - sys.η := by
  classical
  -- `d_{0 b} ≠ 0`
  have hne : ∀ᶠ i in 𝓤, evF sys (A.d 0 b) i ≠ 0 := by
    refine (hb.and A.D_gd.2).mono fun i ⟨h1, h2⟩ h0 => ?_
    rw [h0, zero_mul, abs_zero, mul_zero] at h1
    exact mul_ne_zero h2 (sys.Y_zero_ne i) (abs_nonpos_iff.1 h1)
  have hd0 : A.d 0 b ≠ 0 := by
    rintro h
    obtain ⟨i, hi⟩ := hne.exists
    exact hi (by rw [h, evF_apply]; simp)
  obtain ⟨g₀, hg₀, hrate, hle⟩ := rate_reduced hSU hST hS (A.d_red 0 b) hd0
  refine ⟨hd0, fun g hg => hrate ▸ hle g hg, ⟨g₀, hg₀, hrate.symm⟩, ?_⟩
  -- (9.5)
  have hZ : ∀ᶠ i in 𝓤, sys.Y i (A.idx b) ≠ 0 := A.Z_ne b
  have hgdd : Gd sys (evF sys (A.d 0 b)) := ⟨HB_evF _, hne⟩
  have h95 : rate sys (evF sys A.D) + α sys 0 ≤ rate sys (evF sys (A.d 0 b)) + α sys (A.idx b) := by
    have hx := A.D_gd.mul (Gd_Y0 (sys := sys))
    have hy := hgdd.mul (Gd_Y hZ)
    have hr : (0 : ℝ) < A.r := by
      have := Fin.pos b
      exact_mod_cast this
    have := rate_le hx hy (t := 0) hr (hb.mono fun i hi => by
      simp only [zero_mul, Real.rpow_zero, mul_one, Pi.mul_apply]
      exact_mod_cast hi)
    rw [zero_add, rate_mul A.D_gd Gd_Y0, rate_mul hgdd (Gd_Y hZ)] at this
    unfold α
    exact this
  -- the support of `J_{N b} - d_{0 b}`
  intro N g hg
  have hJ : Jf sys A N b - A.d 0 b = ∑ j ∈ range N, shift (δe (j + 1)) (A.d (ψb sys j) b) -
      ∑ j ∈ range N, shift (δe j) (A.d (φb sys j) b) := by
    rw [Jf]
    abel
  rw [hJ] at hg
  have hsub := Finsupp.support_sub (f := ∑ j ∈ range N, shift (δe (j + 1)) (A.d (ψb sys j) b))
    (g := ∑ j ∈ range N, shift (δe j) (A.d (φb sys j) b))
  rcases Finset.mem_union.1 (hsub hg) with hg | hg
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (support_shift _ _ hj)
    obtain ⟨hY, hρ⟩ := A.bound (ψb sys j) b g' hg'
    have := gap_ψ j hY
    rw [ρ_add]
    linarith
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (support_shift _ _ hj)
    obtain ⟨hY, hρ⟩ := A.bound (φb sys j) b g' hg'
    have := gap_φ j hY
    rw [ρ_add]
    linarith

end Ns

end CycleProductsFactorComplexityAffineWalks
