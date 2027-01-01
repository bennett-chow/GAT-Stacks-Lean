/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalFlux
import RicciFlow.VolumeDichotomy.SignedBianchiPairing

/-! # The actual vector test equals the metric covector pairing in weak Bianchi -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- Raising the metric-lowered actual vector returns that vector. -/
theorem axial_mixed_sharp_lower_vector (g : SmoothRiemannianMetric I M)
    (Z : SmoothTangentField (I := I) (M := M)) (x : M) :
    cotangentSharp g x (partialEval0SField (metricTensorField g) Z x) = Z x := by
  apply metricFlatLinear_injective g x
  ext V
  change g.inner x (cotangentSharp g x (partialEval0SField (metricTensorField g) Z x)) V =
    g.inner x (Z x) V
  rw [cotangentSharp_inner_eval]
  have hv : (fun _ : Fin 1 => V) = ![V] := by funext i; fin_cases i; rfl
  rw [hv, partialEval0SField_apply, tensor0S_curry_apply_cons]
  rw [metricTensorField_apply]
  rfl

omit [I.Boundaryless] [T2Space M] in
/-- This is the exact bridge from div C0(Z) in the mixed density to the
native covector pairing in compact Gaussian weak testing. -/
theorem axial_mixed_covector_lower_pairing (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 1 I x) (Z : SmoothTangentField (I := I) (M := M)) :
    inner0S g x 1 A (partialEval0SField (metricTensorField g) Z x) = A ![Z x] := by
  rw [inner0S_one_eq_cotangent, cotangentInner_eq_sharp, axial_mixed_sharp_lower_vector,
    cotangentSharp_inner_eval]
  have hv : (fun _ : Fin 1 => Z x) = ![Z x] := by funext i; fin_cases i; rfl
  rw [hv]

end RicciFlow.VolumeDichotomy
