/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric
import RicciFlow.VolumeDichotomy.SignedNormalRadial

/-! # Radial component of the full second unit-normal jet -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Unit normalization determines the radial component of the full second
normal jet, before taking any trace. No second derivative is assumed bounded. -/
theorem unit_normal_second_covector_radial
    (g : SmoothRiemannianMetric I M) (ν X Y : SmoothTangentField (I := I) (M := M))
    (x : M) (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1) :
    let β := partialEval0SField (metricTensorField g) ν
    metricNabla0S g (metricNabla0S g β) x ![X x,Y x,ν x] =
      -g.inner x (metricCov g (fun y => ν y) x (Y x))
        (metricCov g (fun y => ν y) x (X x)) := by
  intro β
  have hz : (fun y => metricNabla0S g β y ![Y y,ν y]) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hunit.eventuallyEq_nhds] with y hy
    rw [metricNabla_lowered_field_apply]
    exact orthogonal_unit_derivative g ν hy (Y y)
  have hc : metricNabla0S g β x ![metricCov g (fun y => Y y) x (X x),ν x] = 0 := by
    rw [metricNabla_lowered_field_apply]
    exact orthogonal_unit_derivative g ν hunit _
  rw [metricNabla_twoTensor_moving_frame, mvfderiv_eventuallyEq_congr (X x) hz,
    mvfderiv_const,hc,metricNabla_lowered_field_apply]
  simp only [zero_apply,neg_zero,zero_sub]

end RicciFlow.VolumeDichotomy
