/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.UniformPacking

/-!
# Finite internal starting covers at a prescribed relative scale

The centers stay in the actual target. The count is chosen before the center,
parent radius and target set, using existing separated-cover and packing APIs.
This is the finite-root input for the fixed-parent refinement construction.
-/

section

open Set Metric
open scoped NNReal
noncomputable section
namespace Metric

/-- Every subset of a parent ball has an internal finite cover by balls at
one prescribed positive relative radius, with a uniform number of roots. -/
theorem exists_uniform_finite_internal_relative_ball_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (χ : ℝ) (hχ : 0 < χ) :
    ∃ N : ℕ, ∀ (p : E) (R : ℝ), 0 < R → ∀ W : Set E, W ⊆ ball p R →
      ∃ C : Finset E, (∀ x ∈ C, x ∈ W) ∧ C.card ≤ N ∧
        W ⊆ ⋃ x ∈ C, ball x (χ * R) := by
  classical
  let δ : ℝ≥0 := ⟨χ / 5, by positivity⟩
  have hδ : 0 < δ := by change (0 : ℝ) < χ / 5; positivity
  obtain ⟨N, hN⟩ := exists_card_bound_separated_closedBall (E := E) 1 hδ
  obtain ⟨_M, hcover⟩ := exists_finite_separated_cover_bounded_overlap (E := E)
  refine ⟨N, ?_⟩
  intro p R hR W hW
  have hbound : TotallyBounded W :=
    (isCompact_closedBall p R).totallyBounded.subset (hW.trans ball_subset_closedBall)
  obtain ⟨C, hC, hnear, hsep, _hMultiplicity⟩ := hcover W hbound (χ * R) (mul_pos hχ hR)
  refine ⟨C, hC, hN p R hR C ?_ ?_, ?_⟩
  · intro x hx
    simpa only [one_mul] using (show dist x p < R from hW (hC x hx)).le
  · intro x hx y hy hxy
    change χ / 5 * R < dist x y
    have hs := hsep x hx y hy hxy
    nlinarith only [hs]
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    change dist x y < χ * R
    have hp := mul_pos hχ hR
    linarith only [hxy, hp]

end Metric
end

end
