/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricL2
import RicciFlow.Analysis.Sobolev.CovariantLowerOrder
import RicciFlow.Analysis.Sobolev.PrincipalLaplacian

/-!
# Geometric differential operators after changing the reference metric

The metric change is identity on the smooth tensor field. We identify its
first derivative and rough Laplacian on the reference Sobolev scale.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem exists_compact_tensor (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : SmoothCcTensor g 0 s) :
    ∃ F : Tensor0SField (I := I) (M := M) ∞ s, compactCovariantTensor g F = T := by
  let F : Tensor0SField (I := I) (M := M) ∞ s :=
    ⟨unitEvalSection g s T, contMDiff_unitEvalSection g s T⟩
  refine ⟨F, smoothCcTensor_ext_of_unitModel g (fun x => ?_)⟩
  change Tensor0SSpace.toModel
      ((compactCovariantTensor g F).toSection x (unitZeroSec (I := I) x)) = _
  rw [compactCovariantTensor_apply_unit]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem compact_sub (g : SmoothRiemannianMetric I M) {s : ℕ}
    (F G : Tensor0SField (I := I) (M := M) ∞ s) :
    compactCovariantTensor g (F - G) = compactCovariantTensor g F -
      compactCovariantTensor g G := by
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  change Tensor0SSpace.toModel
      ((compactCovariantTensor g (F - G)).toSection x (unitZeroSec (I := I) x)) =
    Tensor0SSpace.toModel
      (((compactCovariantTensor g F).toSection x - (compactCovariantTensor g G).toSection x)
        (unitZeroSec (I := I) x))
  rw [sub_apply, compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit,
    compactCovariantTensor_apply_unit]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Covariant differentiation after metric change equals the reference
derivative plus the actual connection-difference coefficient. -/
theorem tensorCoreMetricEquiv_covGrad (q g : SmoothRiemannianMetric I M)
    (s : ℕ) (T : SmoothCcTensor q 0 s) :
    tensorCoreMetricEquiv g q 0 (s + 1)
        (covGrad g 0 s (tensorCoreMetricEquiv q g 0 s T)) =
      covGrad q 0 s T + operatorFieldApply q s (s + 1)
        (covariantDifferenceCoefficient q g s) T := by
  obtain ⟨F, rfl⟩ := exists_compact_tensor q T
  change tensorCoreMetricEquiv g q 0 (s + 1) (covGrad g 0 s (compactCovariantTensor g F)) = _
  rw [covGrad_compactCovariantTensor, covGrad_compactCovariantTensor,
    covariantDifferenceCoefficient_apply_compactCovariantTensor, lapDiffFlux, compact_sub]
  change compactCovariantTensor q (metricNabla0S g F) = _
  abel

omit [SigmaCompactSpace M] in
private theorem rawLap_compact (g : SmoothRiemannianMetric I M) {s : ℕ}
    (F : Tensor0SField (I := I) (M := M) ∞ s) :
    rawTensorConnLapSmooth g 0 s (compactCovariantTensor g F) =
      compactCovariantTensor g (roughLap0SField g F) := by
  rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank]
  simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, covGrad_compactCovariantTensor]
  change operatorFieldApply g (s + 2) s (secondMetricCometricDoubleTraceField g g s)
    (compactCovariantTensor g (metricNabla0S g (metricNabla0S g F))) = _
  rw [cometricDoubleTraceField_apply_compactCovariantTensor]
  rfl

/-- The complete rough Laplacian of `g`, acting on the Sobolev scale of `q`. -/
def covariantRoughLaplacianHs (q g : SmoothRiemannianMetric I M) (s n : ℕ) :
    TensorHs q 0 s ((n : ℝ) + 2) →L[ℝ] TensorHs q 0 s (n : ℝ) :=
  covariantPrincipalPartHs q g s n + (covariantLowerOrderHs q g s n).comp
    (tensorHsInclusion (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith))

/-- The bounded reference-space operator is the actual geometric rough
Laplacian on every smooth tensor, with no change in the represented field. -/
theorem covariantRoughLaplacianHs_apply_ccTensorToHs
    (q g : SmoothRiemannianMetric I M) (s n : ℕ) (T : SmoothCcTensor q 0 s) :
    covariantRoughLaplacianHs q g s n (ccTensorToHs q s ((n : ℝ) + 2) T) =
      ccTensorToHs q s (n : ℝ) (tensorCoreMetricEquiv g q 0 s
        (rawTensorConnLapSmooth g 0 s (tensorCoreMetricEquiv q g 0 s T))) := by
  obtain ⟨F, rfl⟩ := exists_compact_tensor q T
  simp only [covariantRoughLaplacianHs, add_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_ccTensorToHs]
  rw [roughLaplacian_sobolev_decomposition]
  change _ = ccTensorToHs q s (n : ℝ) (tensorCoreMetricEquiv g q 0 s
    (rawTensorConnLapSmooth g 0 s (compactCovariantTensor g F)))
  rw [rawLap_compact]
  rfl

end RicciFlow.Analysis.Sobolev
