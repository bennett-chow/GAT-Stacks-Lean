/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Equation

/-! The shifted connection Laplacian as an isomorphism on the spectral scale. -/

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- `1 - Δ` gains two derivatives when inverted, at every real spectral order. -/
def tensorOneSubLaplacianEquiv (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    TensorHs g r s (σ + 2) ≃ₗᵢ[ℝ] TensorHs g r s σ :=
  (tensorFractionalPowerEquiv 1 (σ + 2)).trans
    (TensorHs.castEquiv (by ring : σ + 2 - 2 * 1 = σ))

omit [NeZero (Module.finrank ℝ E)] in
/-- Its spectral multiplier is precisely `1 + λ`. -/
theorem tensorOneSubLaplacianEquiv_coeff (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (σ : ℝ) (u : TensorHs g r s (σ + 2)) (i : TensorEigenIdx g r s) :
    (tensorOneSubLaplacianEquiv g r s σ u).coeff i =
      (1 + TensorEigenIdx.lambda i) * u.coeff i := by
  simp only [tensorOneSubLaplacianEquiv, LinearIsometryEquiv.trans_apply,
    TensorHs.castEquiv_coeff, tensorFractionalPowerEquiv_coeff,
    tensorSobolevWeight, Real.rpow_one]

omit [NeZero (Module.finrank ℝ E)] in
/-- Agreement with the existing inclusion and connection Laplacian, rather
than only an abstract isomorphism between Hilbert spaces. -/
theorem tensorOneSubLaplacianEquiv_toContinuousLinearMap
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (σ : ℝ) :
    (tensorOneSubLaplacianEquiv g r s σ).toContinuousLinearEquiv.toContinuousLinearMap =
      tensorHsInclusion (show σ ≤ σ + 2 by linarith) -
        tensorScaleLaplacian (g := g) (r := r) (s := s) σ := by
  ext u : 1
  ext i
  change (tensorOneSubLaplacianEquiv g r s σ u).coeff i =
    (tensorHsInclusion (show σ ≤ σ + 2 by linarith) u).coeff i -
      (tensorScaleLaplacian σ u).coeff i
  rw [tensorHsInclusion_coeff_apply, tensorScaleLaplacian_coeff]
  rw [tensorOneSubLaplacianEquiv_coeff]
  ring

end RicciFlow.Analysis
