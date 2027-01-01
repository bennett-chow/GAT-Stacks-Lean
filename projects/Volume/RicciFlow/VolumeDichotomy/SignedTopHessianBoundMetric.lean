/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundIdentity
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # The physical lowered-field derivative and scalar differential -/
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

omit [I.Boundaryless] [T2Space M] in
/-- Lowering an actual field uses the same physical metric as its derivative. -/
theorem lowered_field_covector_apply
    (g : SmoothRiemannianMetric I M) (X : SmoothTangentField (I := I) (M := M))
    (x : M) (V : TangentSpace I x) :
    partialEval0SField (metricTensorField g) X x ![V] = g.inner x (X x) V := by
  rw [partialEval0SField_apply,tensor0S_curry_apply_cons]
  exact metricTensorField_apply g x ![X x,V]

/-- Metric compatibility identifies the covariant derivative of X-flat with
its actual ambient covariant derivative. -/
theorem metricNabla_lowered_field_apply
    (g : SmoothRiemannianMetric I M) (X : SmoothTangentField (I := I) (M := M))
    (x : M) (U V : TangentSpace I x) :
    metricNabla0S g (partialEval0SField (metricTensorField g) X) x ![U,V] =
      g.inner x (metricCov g (fun y => X y) x U) V := by
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x U
  obtain ⟨Z,hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x V
  have h := metricNabla_oneTensor_moving_frame g
    (partialEval0SField (metricTensorField g) X) Y Z x
  simp only [lowered_field_covector_apply] at h
  have hi := (LeviCivita_isMetricCompatible g).apply X.mdifferentiableAt Z.mdifferentiableAt (Y x)
  change mvfderiv I (fun y => g.inner y (X y) (Z y)) x (Y x) =
    g.inner x (metricCov g (fun y => X y) x (Y x)) (Z x) +
      g.inner x (X x) (metricCov g (fun y => Z y) x (Y x)) at hi
  rw [hi,hY,hZ] at h
  exact h.trans (by ring)

omit [I.Boundaryless] [T2Space M] in
/-- The canonical lowered gradient is exactly the scalar differential. -/
theorem lowered_gradient_covector_apply
    (g : SmoothRiemannianMetric I M) (w : C^∞⟮I, M; ℝ⟯)
    (G : SmoothTangentField (I := I) (M := M)) (x : M)
    (hG : G x = gradFun g w x) (V : TangentSpace I x) :
    partialEval0SField (metricTensorField g) G x ![V] = mvfderiv I w x V := by
  rw [lowered_field_covector_apply,hG,← gradient_eq_gradFun]
  exact inner_gradientFun g w x V

end RicciFlow.VolumeDichotomy
