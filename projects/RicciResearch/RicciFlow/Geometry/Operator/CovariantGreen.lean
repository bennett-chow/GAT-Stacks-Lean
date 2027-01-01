/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantCore
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame

/-!
# The covariant Green identity on a closed manifold

This compares the canonical all-covariant tensor operators with the existing
compactly supported integration-by-parts theorem. The model space need not
carry a chosen inner product: all contractions use the Riemannian metric.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.TensorMetric
open scoped Manifold Topology ContDiff BigOperators

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem covDiv_compactCovariantTensor [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (V : Tensor0SField (I := I) (M := M) ∞ (s + 1)) (x : M) :
    (covDivergence g s (compactCovariantTensor g V)).toSection x (unitZeroSec (I := I) x) =
      covDiv0SField g V x := by
  classical
  apply tensor0SSpace_ext
  intro slots
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame]
  change ((∑ i : Fin (Module.finrank ℝ E),
    covDivergenceBilinear g s (compactCovariantTensor g V) x
      (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x))
      (unitZeroSec (I := I) x)) slots = _
  rw [sum_apply, Tensor0SSpace.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hsmooth := (smoothOrthoFrame_smooth g x i).contMDiffAt.mdifferentiableAt (x := x)
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [codiffPsi_apply g s (compactCovariantTensor g V) x hsmooth hsmooth]
  exact covariantDerivative_unitScalarLift_apply_unit g V x (smoothOrthoFrame g x i x)
    (Fin.cons (smoothOrthoFrame g x i x) slots)

private theorem covariant_green_positive_dimension [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s)
    (V : Tensor0SField (I := I) (M := M) ∞ (s + 1)) :
    (∫ x, inner0S g x (s + 1) (metricNabla0S g T x) (V x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, inner0S g x s (T x) (covDiv0SField g V x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence g s
    (compactCovariantTensor g T) (compactCovariantTensor g V)
  unfold tensorL2Inner at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards [] with x
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, covGrad_compactCovariantTensor_apply_unit]
    change inner0S g x (s + 1) (metricNabla0S g T x) (V x) =
      inner0S g x (s + 1) (metricNabla0S g T x)
        (unitScalarRSLiftSection (fun y => V y) x (unitZeroSec (I := I) x))
    rw [unitScalarRSLiftSection_apply_unit]
  · congr 1
    apply integral_congr_ae
    filter_upwards [] with x
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, covDiv_compactCovariantTensor]
    change inner0S g x s (T x) (covDiv0SField g V x) =
      inner0S g x s
        (unitScalarRSLiftSection (fun y => T y) x (unitZeroSec (I := I) x))
        (covDiv0SField g V x)
    rw [unitScalarRSLiftSection_apply_unit]

/-- Covariant differentiation and minus covariant divergence are formal
adjoints for the actual tensor metric and Riemannian volume on a closed
manifold, including dimension zero. -/
theorem integral_metricNabla_eq_neg_covDiv
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s)
    (V : Tensor0SField (I := I) (M := M) ∞ (s + 1)) :
    (∫ x, inner0S g x (s + 1) (metricNabla0S g T x) (V x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, inner0S g x s (T x) (covDiv0SField g V x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  by_cases hd : Module.finrank ℝ E = 0
  · have hV : V = 0 := by
      apply ContMDiffSection.ext
      intro x
      have hdx : Module.finrank ℝ (TangentSpace I x) = 0 := hd
      let : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hdx
      apply ContinuousMultilinearMap.ext
      intro z
      exact (V x).map_coord_zero 0 (Subsingleton.elim _ _)
    have hn : metricNabla0S g (0 : Tensor0SField (I := I) (M := M) ∞ (s + 1)) = 0 := by
      simpa only [zero_smul] using metricNabla0S_smul g 0
        (0 : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    have hv : covDiv0SField g V = 0 := by
      rw [hV, covDiv0SField, hn, traceFirstTwo_zero]
    have hz (k : ℕ) (x : M) (A : Tensor0SSpace k I x) : inner0S g x k A 0 = 0 := by
      simpa only [zero_smul, zero_mul] using inner0S_smul_right g x k 0 A 0
    rw [hv, hV]
    change (∫ x, inner0S g x (s + 1) (metricNabla0S g T x) 0
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, inner0S g x s (T x) 0 ∂riemannianVolumeMeasure (I := I) (M := M) g)
    simp only [hz, integral_zero, neg_zero]
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    exact covariant_green_positive_dimension g T V

end RicciFlow.Geometry.Operator
