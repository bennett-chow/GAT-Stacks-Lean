/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SecondMoment
import HarmonicMaps.Geometry.AffineDistance

/-!
# The second moment relative to an affine subspace

Translating an affine plane through the mean removes a nonnegative squared-distance
term. This proves the affine reduction in Chow–Jiang–Naber, Chapter 7,
`p:beta_second_moment`, snapshot `received-2026-10-23`, without presupposing that
a best plane exists.
-/

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (s : AffineSubspace ℝ E) [Nonempty s] [s.direction.HasOrthogonalProjection]

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [CompleteSpace E] {f : Ω → E}

/-- Exact decomposition of the mean squared distance to an affine subspace into
the centered normal second moment and the squared distance of the mean. -/
theorem integral_infDist_sq_eq_centered (hf : MemLp f 2 μ) :
    ∫ x, Metric.infDist (f x) (s : Set E) ^ 2 ∂μ =
      (∫ x, ‖s.directionᗮ.starProjection (f x - ∫ y, f y ∂μ)‖ ^ 2 ∂μ) +
        Metric.infDist (∫ y, f y ∂μ) (s : Set E) ^ 2 := by
  obtain ⟨⟨a, ha⟩⟩ := (inferInstance : Nonempty s)
  simp_rw [s.infDist_eq_norm_starProjection_orthogonal ha]
  exact s.directionᗮ.starProjection.integral_norm_sub_sq_eq_centered hf a

/-- Moving a plane through the mean removes exactly the squared distance of the
mean to the original plane. -/
theorem integral_infDist_sq_eq_integral_infDist_mk'_sq_add (hf : MemLp f 2 μ) :
    ∫ x, Metric.infDist (f x) (s : Set E) ^ 2 ∂μ =
      (∫ x, Metric.infDist (f x) (mk' (∫ y, f y ∂μ) s.direction : Set E) ^ 2 ∂μ) +
        Metric.infDist (∫ y, f y ∂μ) (s : Set E) ^ 2 := by
  simpa only [infDist_mk'_eq_norm_starProjection_orthogonal] using
    s.integral_infDist_sq_eq_centered hf

/-- The translate of an affine subspace through the mean has no larger mean
squared approximation error. -/
theorem integral_infDist_mk'_sq_le (hf : MemLp f 2 μ) :
    (∫ x, Metric.infDist (f x) (mk' (∫ y, f y ∂μ) s.direction : Set E) ^ 2 ∂μ) ≤
      ∫ x, Metric.infDist (f x) (s : Set E) ^ 2 ∂μ := by
  rw [s.integral_infDist_sq_eq_integral_infDist_mk'_sq_add hf]
  exact le_add_of_nonneg_right (sq_nonneg _)

end AffineSubspace
