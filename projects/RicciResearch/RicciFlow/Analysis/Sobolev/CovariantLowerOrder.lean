/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantPrincipalPart
import RicciFlow.Geometry.Connection.CovariantDifference
import RicciFlow.Geometry.Operator.CovariantCore

/-!
# Lower-order connection corrections on a fixed Sobolev scale

Writing nabla_g = nabla_0 + B, the difference from the principal Hessian is
nabla_0(B T) + B(nabla_0 T) + B(B T). Each term is bounded H^(n+1) → H^n.
We retain the derivative of B T as a composition, so the formula is intrinsic
and no coordinate expansion of derivatives of the coefficients is needed.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Connection RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The lower-order connection correction before applying the metric trace. -/
def covariantConnectionRemainderCc (g0 g1 : SmoothRiemannianMetric I M) (p : ℕ)
    (W : SmoothCcTensor g0 0 p) : SmoothCcTensor g0 0 (p + 2) :=
  covGrad g0 0 (p + 1)
      (operatorFieldApply g0 p (p + 1) (covariantDifferenceCoefficient g0 g1 p) W) +
    operatorFieldApply g0 (p + 1) (p + 2) (covariantDifferenceCoefficient g0 g1 (p + 1))
      (covGrad g0 0 p W) +
    operatorFieldApply g0 (p + 1) (p + 2) (covariantDifferenceCoefficient g0 g1 (p + 1))
      (operatorFieldApply g0 p (p + 1) (covariantDifferenceCoefficient g0 g1 p) W)

/-- The connection correction is a bounded operator losing only one
Sobolev derivative, after tracing with the evolving metric. -/
def covariantLowerOrderHs (g0 g1 : SmoothRiemannianMetric I M) (p n : ℕ) :
    TensorHs g0 0 p ((n : ℝ) + 1) →L[ℝ] TensorHs g0 0 p (n : ℝ) := by
  let Bp := covariantDifferenceCoefficient g0 g1 p
  let Bp1 := covariantDifferenceCoefficient g0 g1 (p + 1)
  let Bup : TensorHs g0 0 p ((n : ℝ) + 1) →L[ℝ]
      TensorHs g0 0 (p + 1) ((n : ℝ) + 1) :=
    (tensorHsInclusion (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))).comp
      ((appHs g0 p (p + 1) (n + 1) Bp).comp
        (tensorHsInclusion (by norm_num : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1)))
  let D (q : ℕ) : TensorHs g0 0 q ((n : ℝ) + 1) →L[ℝ]
      TensorHs g0 0 (q + 1) (n : ℝ) :=
    (iterCovGradHs g0 q 1 n).comp
      (tensorHsInclusion (by norm_num : (n : ℝ) + ((1 : ℕ) : ℝ) ≤ (n : ℝ) + 1))
  exact (appHs g0 (p + 2) p n (secondMetricCometricDoubleTraceField g0 g1 p)).comp
    ((D (p + 1)).comp Bup +
      (appHs g0 (p + 1) (p + 2) n Bp1).comp (D p) +
      (appHs g0 (p + 1) (p + 2) n Bp1).comp
        ((appHs g0 p (p + 1) n Bp).comp
          (tensorHsInclusion (g := g0) (r := 0) (s := p)
            (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))))

/-- The Sobolev correction agrees with the complete smooth connection
correction on the dense smooth core. -/
theorem covariantLowerOrderHs_apply_ccTensorToHs
    (g0 g1 : SmoothRiemannianMetric I M) (p n : ℕ) (W : SmoothCcTensor g0 0 p) :
    covariantLowerOrderHs g0 g1 p n (ccTensorToHs g0 p ((n : ℝ) + 1) W) =
      ccTensorToHs g0 p (n : ℝ)
        (operatorFieldApply g0 (p + 2) p (secondMetricCometricDoubleTraceField g0 g1 p)
          (covariantConnectionRemainderCc g0 g1 p W)) := by
  simp only [covariantLowerOrderHs,
    ContinuousLinearMap.comp_apply, add_apply,
    appHs_apply_ccTensorToHs, iterCovGradHs_apply_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [← ccTensorToHs_add, ← ccTensorToHs_add, appHs_apply_ccTensorToHs]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
/-- The smooth connection coefficient acts as the actual difference of
metric covariant derivatives under the canonical tensor representation. -/
theorem covariantDifferenceCoefficient_apply_compactCovariantTensor
    (g0 g1 : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ p) :
    operatorFieldApply g0 p (p + 1) (covariantDifferenceCoefficient g0 g1 p)
      (compactCovariantTensor g0 T) = compactCovariantTensor g0 (lapDiffFlux g1 g0 T) := by
  apply smoothCcTensor_ext_of_unitModel g0
  intro x
  change Tensor0SSpace.toModel
    ((covariantDifferenceCoefficient g0 g1 p).toSection x
      ((compactCovariantTensor g0 T).toSection x (unitZeroSec (I := I) x))) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (lapDiffFlux g1 g0 T)).toSection x (unitZeroSec (I := I) x))
  rw [compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit]
  change Tensor0SSpace.toModel (covariantDifferenceFib g1 g0 p x (T x)) = _
  rw [covariantDifferenceFib_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem compact_tensor_add
    (g : SmoothRiemannianMetric I M) {p : ℕ}
    (T U : Tensor0SField (I := I) (M := M) ∞ p) :
    compactCovariantTensor g (T + U) = compactCovariantTensor g T + compactCovariantTensor g U := by
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  rw [unitModel_add]
  change Tensor0SSpace.toModel ((compactCovariantTensor g (T + U)).toSection x
    (unitZeroSec (I := I) x)) =
    Tensor0SSpace.toModel ((compactCovariantTensor g T).toSection x (unitZeroSec (I := I) x)) +
    Tensor0SSpace.toModel ((compactCovariantTensor g U).toSection x (unitZeroSec (I := I) x))
  simp only [compactCovariantTensor_apply_unit, ContMDiffSection.coe_add, Pi.add_apply,
    Tensor0SSpace.toModel_add]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The smooth remainder is exactly the three geometric connection terms. -/
theorem covariantConnectionRemainderCc_compactCovariantTensor
    (g0 g1 : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ p) :
    covariantConnectionRemainderCc g0 g1 p (compactCovariantTensor g0 T) =
      compactCovariantTensor g0
        (metricNabla0S g0 (lapDiffFlux g1 g0 T) +
          lapDiffFlux g1 g0 (metricNabla0S g0 T) +
          lapDiffFlux g1 g0 (lapDiffFlux g1 g0 T)) := by
  simp only [covariantConnectionRemainderCc,
    covariantDifferenceCoefficient_apply_compactCovariantTensor,
    covGrad_compactCovariantTensor, compact_tensor_add]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Coefficient application realizes the intrinsic trace on the canonical
smooth covariant tensor representation. -/
theorem cometricDoubleTraceField_apply_compactCovariantTensor
    (g0 g1 : SmoothRiemannianMetric I M) {p : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ (p + 2)) :
    operatorFieldApply g0 (p + 2) p (secondMetricCometricDoubleTraceField g0 g1 p)
      (compactCovariantTensor g0 T) =
        compactCovariantTensor g0 (metricTraceFirstTwoField g1 T) := by
  apply smoothCcTensor_ext_of_unitModel g0
  intro x
  change Tensor0SSpace.toModel
    (cometricDoubleTraceFib g1 p x
      ((compactCovariantTensor g0 T).toSection x (unitZeroSec (I := I) x))) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor g0 (metricTraceFirstTwoField g1 T)).toSection x
        (unitZeroSec (I := I) x))
  rw [compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit]
  congr 1
  apply tensor0SSpace_ext
  intro slots
  rw [cometricDoubleTraceFib_eq_metricTrace, metricTraceFirstTwoField_apply,
    DifferentialGeometry.Geometry.Operator.metricTraceFirstTwo0STensor_apply]

/-- The full rough Laplacian has the constructed second-order principal
part and a bounded first-order remainder, on every smooth covariant tensor. -/
theorem roughLaplacian_sobolev_decomposition
    (g0 g1 : SmoothRiemannianMetric I M) (p n : ℕ)
    (T : Tensor0SField (I := I) (M := M) ∞ p) :
    covariantPrincipalPartHs g0 g1 p n
        (ccTensorToHs g0 p ((n : ℝ) + 2) (compactCovariantTensor g0 T)) +
      covariantLowerOrderHs g0 g1 p n
        (ccTensorToHs g0 p ((n : ℝ) + 1) (compactCovariantTensor g0 T)) =
      ccTensorToHs g0 p (n : ℝ) (compactCovariantTensor g0 (roughLap0SField g1 T)) := by
  rw [covariantPrincipalPartHs_apply_ccTensorToHs, covariantLowerOrderHs_apply_ccTensorToHs,
    covariantConnectionRemainderCc_compactCovariantTensor]
  simp only [iteratedCovGrad_succ, iteratedCovGrad_zero, covGrad_compactCovariantTensor]
  rw [cometricDoubleTraceField_apply_compactCovariantTensor,
    cometricDoubleTraceField_apply_compactCovariantTensor, ← ccTensorToHs_add,
    ← compact_tensor_add]
  congr 2
  rw [rough_laplacian_connection_difference g1 g0]
  simp only [metricTraceFirstTwoField_add]
  abel

end RicciFlow.Analysis.Sobolev
