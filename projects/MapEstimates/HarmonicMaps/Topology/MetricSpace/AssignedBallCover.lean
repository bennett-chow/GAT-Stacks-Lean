/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Countable finite-colored covers at assigned radii

The proof is a direct adapter of the topological
Besicovitch theorem: selected centers stay in the original set, the radii are
unchanged, and every point is covered. Countability follows from disjointness
of the corresponding nonempty open balls. No measure or fine-cover assumption
is used. In the terminal application one assigns half the certified radius.

-/

open Set Metric

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every bounded assignment of positive radii on an arbitrary set has a
countable cover using the same centers and radii, split into at most `5^dim E`
families of disjoint closed balls. The color bound is chosen before the set and
the assignment. No measurability, closure or arbitrary-small-radius hypothesis
is required. -/
theorem exists_countable_disjoint_ball_cover_of_bounded_radii :
    ∃ N : ℕ, N ≤ 5 ^ Module.finrank ℝ E ∧
      ∀ (S : Set E) (r : E → ℝ) (R : ℝ),
        (∀ x ∈ S, 0 < r x) → (∀ x ∈ S, r x ≤ R) →
        ∃ J : Fin N → Set E,
          (∀ i, J i ⊆ S ∧ (J i).Countable ∧
            (J i).PairwiseDisjoint (fun x => closedBall x (r x))) ∧
          S ⊆ ⋃ i, ⋃ x ∈ J i, ball x (r x) := by
  classical
  refine ⟨Besicovitch.multiplicity E, Besicovitch.multiplicity_le, ?_⟩
  intro S r R hpos hbound
  let q : Besicovitch.BallPackage S E :=
    { c := Subtype.val
      r := fun x => r x
      rpos := fun x => hpos x x.property
      r_bound := R
      r_le := fun x => hbound x x.property }
  obtain ⟨s, hdisj, hcover⟩ :=
    Besicovitch.exist_disjoint_covering_families
      (Besicovitch.one_lt_goodτ E)
      (Besicovitch.isEmpty_satelliteConfig_multiplicity E) q
  let J : Fin (Besicovitch.multiplicity E) → Set E :=
    fun i => Subtype.val '' s i
  have hcount (i : Fin (Besicovitch.multiplicity E)) : (s i).Countable := by
    have hopen : (s i).PairwiseDisjoint (fun x => ball (q.c x) (q.r x)) :=
      (hdisj i).mono (fun _ => ball_subset_closedBall)
    exact hopen.countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun x _ => nonempty_ball.mpr (q.rpos x))
  refine ⟨J, ?_, ?_⟩
  · intro i
    refine ⟨?_, (hcount i).image Subtype.val, ?_⟩
    · rintro x ⟨y, _hy, rfl⟩
      exact y.property
    · rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hxy
      exact hdisj i hx' hy' (fun h => hxy (congrArg Subtype.val h))
  · intro x hx
    have hxrange : x ∈ Set.range q.c := ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hxrange)
    obtain ⟨y, hy⟩ := mem_iUnion.mp hi
    obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨(y : E),
      mem_iUnion.mpr ⟨⟨y, hys, rfl⟩, hxy⟩⟩⟩

end Metric
