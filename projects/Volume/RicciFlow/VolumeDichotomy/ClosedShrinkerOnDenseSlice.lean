/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonTensorPullback
import RicciFlow.Geometry.Operator.IntrinsicHessian
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity

/-! # The shrinking soliton equation from dense regular comparison points -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
/-- The tensor identity on a dense family of comparison points fixes the soliton
constant at every point of the native metric, including the omitted comparison points. -/
theorem gradientRicciSoliton_of_dense_tensor_equation
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (τ : ℝ)
    {U : Set M} (dense : Dense U)
    (eqn : ∀ x ∈ U, metricRicciAt g x + hessTensorAt g f x = (1 / (2 * τ)) • metricTensor0S g x) :
    gradientRicciSoliton g f (1 / τ) := by
  let H := hessianSec (metricCov g) (metricCov_smooth g) (f : M → ℝ) f.contMDiff
  let T := metricRicci g + H - (1 / (2 * τ)) • metricTensorField g
  let e (x : M) := normSq0S g x 2 (T x)
  have cont : Continuous e := (Tensor.RSTensor.normSq0S_smooth g T).continuous
  have ev (x : M) : T x = metricRicciAt g x + hessTensorAt g f x -
      (1 / (2 * τ)) • metricTensor0S g x := by
    have gm : metricTensorField g x = metricTensor0S g x := by
      ext v
      rw [metricTensorField_apply,metricTensor0S_apply]
    change metricRicci g x + H x - (1 / (2 * τ)) • metricTensorField g x = _
    rw [metricRicci_apply,hessianSec_eq_hessTensorAt g f.contMDiff x,gm]
  have zero : EqOn e (fun _ => 0) U := by
    intro x hx
    exact (normSq0S_eq_zero_iff g x 2 _).mpr ((ev x).trans (sub_eq_zero.mpr (eqn x hx)))
  have everywhere := Continuous.ext_on dense cont continuous_const zero
  have tensors (x : M) : metricRicciAt g x + H x = (1 / (2 * τ)) • metricTensor0S g x := by
    have h := (normSq0S_eq_zero_iff g x 2 (T x)).mp (congrFun everywhere x)
    rw [ev] at h
    rw [show H x = hessTensorAt g f x from hessianSec_eq_hessTensorAt g f.contMDiff x]
    exact sub_eq_zero.mp h
  apply (metricRicciAt_add_hessianSec_eq_iff_gradientRicciSoliton g f _).mp
  have slots := (metricRicciAt_add_hessianSec_eq_smul_metricTensor0S_iff g f τ).mp tensors
  simpa only [div_div, mul_comm τ (2 : ℝ)] using slots

end RicciFlow.VolumeDichotomy
