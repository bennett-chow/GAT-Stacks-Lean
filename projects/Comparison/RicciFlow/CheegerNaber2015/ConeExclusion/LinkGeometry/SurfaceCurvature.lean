/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.Umbilic
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseFlat
import RicciFlow.CheegerNaber2015.ConeExclusion.SurfaceLink
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! The angular surface of the split limit has Gaussian curvature one and Ricci tensor g. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace Metric.SplitCone.SmoothSurfaceLink
open DifferentialGeometry Geometry Geometry.Curvature Geometry.Operator Tensor0SBundle
variable {k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The full Gauss curvature tensor of the actual unit link has the curvature-one form. -/
theorem surfaceCurvature (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) (x : Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ u v w a : TangentSpace (𝓡 2) x, metricRm04StandardAt S.linkMetric x u v w a =
      S.linkMetric.inner x u a * S.linkMetric.inner x v w -
        S.linkMetric.inner x u w * S.linkMetric.inner x v a := by
  let := S.linkAtlas
  let := S.linkManifold
  intro u v w a
  have h := gauss_equation_of_inner_map contMDiff_coneUnitSlice (transverseMetric_unitSlice_inner S)
    x u v w a
  have hflat (v₁ v₂ v₃ v₄ : TangentSpace 𝓣 (coneUnitSlice x)) :
      metricRm04StandardAt (transverseMetric S) (coneUnitSlice x) v₁ v₂ v₃ v₄ = 0 := by
    rw [metricRm04StandardAt_apply, metricRm04At_transverseMetric_eq_zero S hn]
    rfl
  have pair (b c : ℝ) : (transverseMetric S).inner (coneUnitSlice x) (b, 0) (c, 0) = b * c := by
    erw [transverseMetric_inner S]
    change b * c + (1 : ℝ) ^ 2 * S.linkMetric.inner x (0 : TangentSpace (𝓡 2) x) 0 = b * c
    rw [map_zero]
    ring
  rw [hflat, zero_add] at h
  simp only [secondFundamentalForm_coneUnitSlice S] at h
  erw [pair, pair, neg_mul_neg, neg_mul_neg] at h
  exact h

/-- The intrinsic Einstein identity used in (5.13), in the induced metric on the original link. -/
theorem ricci_eq_metric (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) (x : Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ u v : TangentSpace (𝓡 2) x, ricciTensor S.linkMetric x u v = S.linkMetric.inner x u v := by
  let := S.linkAtlas
  let := S.linkManifold
  let g := S.linkMetric
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hd : Module.finrank ℝ V = 2 := by simp
  have hdT : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := hd
  let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x)) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) x)) := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have h := S.surfaceCurvature hn x (B i) (B j) (B j) (B i)
  rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hd] at h
  have hh : metricScalarAt g x / 2 = 1 := by
    change ∀ i j, S.linkMetric.inner x (B i) (B j) = if i = j then 1 else 0 at hB
    erw [hB i i, hB j j, hB i j, hB j i] at h
    simpa [g, hij, Ne.symm hij] using h
  intro u v
  rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hd, hh, one_mul]

end Metric.SplitCone.SmoothSurfaceLink
