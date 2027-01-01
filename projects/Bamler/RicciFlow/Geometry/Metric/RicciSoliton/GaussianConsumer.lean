/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianRigidity
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianHamiltonNormalization

/-! # The exact global Gaussian identification of a normalized shrinker -/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]

/-- A scalar-zero point of a complete normalized shrinker gives a global
smooth Euclidean identification, with exact pullback metric and normalized
potential equations. The additive potential ambiguity is discharged by the
Hamilton normalization already present in the input. -/
theorem gaussian_diffeomorph_of_normalized_shrinker_scalar_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hg : normalizedGradientRicciSoliton g f) {x : M}
    (hx : metricScalarAt g x = 0) :
    ∃ Ψ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      Diffeomorph.pullbackMetricCross euclideanMetric Ψ = g ∧
      f = gaussianPotential.comp Ψ.toContMDiffMap := by
  obtain ⟨hσ, Ψ, hmetric, hpotential⟩ :=
    isGaussianGradientRicciSoliton_exists_diffeomorph_of_hamiltonNormalized
      (normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero hg hx)
      (normalizedGradientRicciSoliton_hamilton_normalized hg)
  refine ⟨Ψ, ?_, hpotential⟩
  rw [hmetric]
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [scaleMetric_inner, one_mul]

end RicciFlow.Geometry.Metric
