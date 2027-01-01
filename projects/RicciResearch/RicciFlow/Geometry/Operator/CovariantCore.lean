/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame

/-!
# Covariant tensors in the compact smooth Sobolev core

The spectral tensor API represents a covariant tensor as a linear map out
of the scalar tensor fiber. The canonical unit lift identifies this with
the usual tensor bundle and intertwines the actual covariant derivatives.
The model space carries only a normed-space structure.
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

omit [CompactSpace M] in
/-- Evaluation of the induced tensor connection on the canonical scalar lift. -/
theorem covariantDerivative_unitScalarLift_apply_unit (g : SmoothRiemannianMetric I M)
    {s : ℕ} (T : Tensor0SField (I := I) (M := M) ∞ s)
    (x : M) (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (tensorRSCovariantDerivative I M 0 s (LeviCivita g)
      (fun y => unitScalarRSLiftCₛ T y) x v)
      (unitZeroSec (I := I) x) slots =
        metricNabla0S g T x (Fin.cons v slots) := by
  rw [← tensor0SCovariantDerivative_eq_tensorRSCovariantDerivative g s T x v]
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  rw [← nabla0SFun_eq_tensor0SCovariantDerivative g s X T x]
  exact (totalNabla0SFun_apply_section s (LeviCivita g) X T x slots).symm

/-- The canonical scalar lift of a smooth covariant tensor on a closed manifold. -/
def compactCovariantTensor (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s) : SmoothCcTensor g 0 s :=
  ⟨unitScalarRSLiftCₛ T, HasCompactSupport.of_compactSpace _⟩

/-- Covariant differentiation of the lift agrees with the geometric tensor derivative. -/
theorem covGrad_compactCovariantTensor_apply_unit (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s) (x : M) :
    (covGrad g 0 s (compactCovariantTensor g T)).toSection x (unitZeroSec (I := I) x) =
      metricNabla0S g T x := by
  apply tensor0SSpace_ext
  intro slots
  rw [covGrad_toSection_apply]
  change Tensor0SSpace.eval ((covGradBundleEquiv (I := I) 0 s x
    (tensorRSCovariantDerivative I M 0 s (LeviCivita g)
      (compactCovariantTensor g T).toSection x)) (unitZeroSec (I := I) x)) slots = _
  rw [covGradBundleEquiv_apply_eval]
  have hv := covariantDerivative_unitScalarLift_apply_unit
    g T x (slots 0) (Matrix.vecTail slots)
  change (((tensorRSCovariantDerivative I M 0 s (LeviCivita g)
    (fun y => unitScalarRSLiftCₛ T y) x) (slots 0))
      (unitZeroSec (I := I) x)) (Matrix.vecTail slots) = _
  rw [hv]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Matrix.vecTail]

omit [I.Boundaryless] in
/-- Evaluation at the unit scalar recovers the original tensor. -/
theorem compactCovariantTensor_apply_unit (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s) (x : M) :
    (compactCovariantTensor g T).toSection x (unitZeroSec (I := I) x) = T x :=
  unitScalarRSLiftSection_apply_unit (fun y => T y) x

/-- The two smooth-core covariant derivatives coincide as sections, not just
at a single fiber or modulo null sets. -/
theorem covGrad_compactCovariantTensor (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s) :
    covGrad g 0 s (compactCovariantTensor g T) =
      compactCovariantTensor g (metricNabla0S g T) := by
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  change Tensor0SSpace.toModel
    ((covGrad g 0 s (compactCovariantTensor g T)).toSection x (unitZeroSec (I := I) x)) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor g (metricNabla0S g T)).toSection x (unitZeroSec (I := I) x))
  rw [covGrad_compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit]

end RicciFlow.Geometry.Operator
