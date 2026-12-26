/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CycleProductsFactorComplexityAffineWalks.Defs
public import Mathlib.Data.List.Chain

/-!
# Walks with given ends

`G.WalkFrom x y P` says that the edge word `P` is a walk from the vertex `x` to the vertex `y`
(the empty word is a walk from `x` to `x`). This is the form in which the written proof joins
walks end to end: concatenation, powers of closed walks, the walk given by reachability, and a
simple cycle read as a closed walk from its first vertex.
-/

@[expose] public section

namespace CycleProductsFactorComplexityAffineWalks

universe u v

namespace SlopeGraph

variable {V : Type u} {E : Type v} (G : SlopeGraph.{u, v} V E)

/-- `G.WalkFrom x y P`: the edge word `P` is a walk from `x` to `y`. The empty word goes from `x`
to `x`; `e :: P` goes from `x` to `y` if `e` leaves `x` and `P` goes from the target of `e`
to `y`. -/
def WalkFrom : V → V → List E → Prop
  | x, y, [] => x = y
  | x, y, e :: P => G.src e = x ∧ WalkFrom (G.tgt e) y P

variable {G}

/-- Unfolding `WalkFrom` on the empty walk, for `simp`. -/
@[simp] theorem walkFrom_nil {x y : V} : G.WalkFrom x y [] ↔ x = y := Iff.rfl

/-- Unfolding `WalkFrom` on a walk with a first edge, for `simp`. -/
@[simp] theorem walkFrom_cons {x y : V} {e : E} {P : List E} :
    G.WalkFrom x y (e :: P) ↔ G.src e = x ∧ G.WalkFrom (G.tgt e) y P := Iff.rfl

/-- Concatenation of walks, used for every block built in Section 2. -/
theorem WalkFrom.append {x y z : V} {P Q : List E} (hP : G.WalkFrom x y P)
    (hQ : G.WalkFrom y z Q) : G.WalkFrom x z (P ++ Q) := by
  induction P generalizing x with
  | nil => simp only [walkFrom_nil] at hP; subst hP; simpa using hQ
  | cons e P ih => exact ⟨hP.1, ih hP.2⟩

/-- A list of closed walks at one vertex, joined end to end, is a closed walk there. -/
theorem walkFrom_flatten {x : V} {L : List (List E)} (hL : ∀ C ∈ L, G.WalkFrom x x C) :
    G.WalkFrom x x L.flatten := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.flatten_cons]
    exact (hL C (by simp)).append (ih fun D hD => hL D (by simp [hD]))

/-- The power `C^n` of a closed walk is a closed walk at the same vertex. -/
theorem WalkFrom.flatten_replicate {x : V} {C : List E} (hC : G.WalkFrom x x C) (n : ℕ) :
    G.WalkFrom x x (List.replicate n C).flatten :=
  walkFrom_flatten fun _ hD => (List.eq_of_mem_replicate hD) ▸ hC

/-- Consecutive edges of a walk with given ends meet. -/
theorem WalkFrom.tgt_getElem {x y : V} {P : List E} (hP : G.WalkFrom x y P) (i : ℕ)
    (hi : i + 1 < P.length) : G.tgt P[i] = G.src P[i + 1] := by
  induction P generalizing x i with
  | nil => simp at hi
  | cons e P ih =>
    rcases i with _ | i
    · cases P with
      | nil => simp at hi
      | cons f P => exact hP.2.1.symm
    · exact ih hP.2 i (by simpa using hi)

/-- A walk with given ends is a walk. -/
theorem WalkFrom.isWalk {x y : V} {P : List E} (hP : G.WalkFrom x y P) : G.IsWalk P :=
  List.isChain_iff_getElem.2 fun i hi => hP.tgt_getElem i hi

/-- The first edge of a nonempty walk from `x` leaves `x`. -/
theorem WalkFrom.src_getElem_zero {x y : V} {P : List E} (hP : G.WalkFrom x y P)
    (h : 0 < P.length) : G.src P[0] = x := by
  cases P with
  | nil => simp at h
  | cons e P => exact hP.1

/-- The last edge of a nonempty walk to `y` enters `y`. -/
theorem WalkFrom.tgt_getElem_last {x y : V} {P : List E} (hP : G.WalkFrom x y P)
    (h : 0 < P.length) : G.tgt P[P.length - 1] = y := by
  induction P generalizing x with
  | nil => simp at h
  | cons e P ih =>
    cases P with
    | nil => simpa using hP.2
    | cons f P =>
      have := ih hP.2 (by simp)
      simpa using this

/-- Reachability gives a walk: the step from `Reach` to an explicit word of edges. -/
theorem Reach.exists_walkFrom {x y : V} (h : G.Reach x y) : ∃ P : List E, G.WalkFrom x y P := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hac _ ih =>
    obtain ⟨e, he, hec⟩ := hac
    obtain ⟨P, hP⟩ := ih
    exact ⟨e :: P, he, hec ▸ hP⟩

/-- A nonempty walk goes from the source of its first edge to the target of its last edge. -/
theorem IsWalk.walkFrom_cons {e : E} {P : List E} (h : G.IsWalk (e :: P)) :
    G.WalkFrom (G.src e) (G.tgt ((e :: P).getLast (List.cons_ne_nil e P))) (e :: P) := by
  induction P generalizing e with
  | nil => exact ⟨rfl, rfl⟩
  | cons f P ih =>
    have h' := List.isChain_cons_cons.1 h
    refine ⟨rfl, ?_⟩
    rw [h'.1]
    simpa using ih h'.2

/-- A simple cycle is a closed walk from the source of its first edge. -/
theorem IsSimpleCycle.walkFrom {C : List E} (h : G.IsSimpleCycle C) :
    ∃ e P, C = e :: P ∧ G.WalkFrom (G.src e) (G.src e) C := by
  obtain ⟨hne, hw, -, hcl⟩ := h
  obtain ⟨e, P, rfl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨e, P, rfl, ?_⟩
  have h1 := hw.walkFrom_cons
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e P)] at hcl
  simp only [Option.map_some, List.head?_cons, Option.some.injEq] at hcl
  rwa [hcl] at h1

end SlopeGraph

end CycleProductsFactorComplexityAffineWalks
