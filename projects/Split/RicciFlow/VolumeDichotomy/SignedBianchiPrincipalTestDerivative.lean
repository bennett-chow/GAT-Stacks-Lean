/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestField
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundIdentity

/-! # Exact physical coefficient calculus for Z=(8w/(w-b/2))P0 grad w -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- Differentiate an actual tensor contracted against a smooth vector field.
The moving test slot cancels; no synchronous-field hypothesis is used. -/
theorem bianchi_partial_covector_derivative
    (g : SmoothRiemannianMetric I M) (P : Tensor0SField (I := I) (M := M) ∞ 2)
    (X Y U : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricNabla0S g (partialEval0SField P Y) x ![X x,U x] =
      metricNabla0S g P x ![X x,Y x,U x] +
        P x ![metricCov g (fun y => Y y) x (X x),U x] := by
  have he (y : M) (V : TangentSpace I y) :
      partialEval0SField P Y y ![V] = P y ![Y y,V] := by
    rw [partialEval0SField_apply, tensor0S_curry_apply_cons]
    rfl
  have h1 := metricNabla_oneTensor_moving_frame g (partialEval0SField P Y) X U x
  have h2 := metricNabla_twoTensor_moving_frame g P X Y U x
  simp_rw [he] at h1
  linarith only [h1,h2]

omit [I.Boundaryless] in
/-- The covariant scalar Leibniz rule for an actual smooth covector field. -/
theorem bianchi_scalar_covector_derivative
    (g : SmoothRiemannianMetric I M) (T : Tensor0SField (I := I) (M := M) ∞ 1)
    (α : C^∞⟮I, M; ℝ⟯) (X U : SmoothTangentField (I := I) (M := M)) (x : M) :
    metricNabla0S g (tensor0SFieldSmulByFun ∞ (α : M → ℝ) α.contMDiff T) x ![X x,U x] =
      mvfderiv I α x (X x) * T x ![U x] + α x * metricNabla0S g T x ![X x,U x] := by
  have h1 := metricNabla_oneTensor_moving_frame g
    (tensor0SFieldSmulByFun ∞ (α : M → ℝ) α.contMDiff T) X U x
  have h2 := metricNabla_oneTensor_moving_frame g T X U x
  have hs (y : M) : (fun i : Fin 1 => (![U] i) y) = ![U y] := by
    ext i
    fin_cases i
    rfl
  have hreg := tensor0SField_eval_smooth_slots_contMDiffAt T ![U] x
  simp only [hs] at hreg
  have hp := DifferentialGeometry.Geometry.Operator.mvfderiv_mul (X x)
    (α.contMDiff.mdifferentiableAt (by simp)) (hreg.mdifferentiableAt (by simp))
  simp only [tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, smul_eq_mul] at h1
  rw [hp] at h1
  rw [h1,h2]
  ring

/-- The exact test derivative consists only of dα, ∇P0, and the physical
first derivative of grad w. The latter is the intrinsic Hessian of w. -/
theorem bianchiHorizontalTestField_covector_derivative
    (g : SmoothRiemannianMetric I M)
    (ν n X U : SmoothTangentField (I := I) (M := M)) (w α : C^∞⟮I, M; ℝ⟯) (x : M) :
    metricNabla0S g (partialEval0SField (metricTensorField g)
      (bianchiHorizontalTestField g ν n w α)) x ![X x,U x] =
      mvfderiv I α x (X x) * bianchiLowerPlaneTensor g ν n x ![gradFun g w x,U x] +
      α x * (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x ![X x,gradFun g w x,U x] +
        bianchiLowerPlaneTensor g ν n x
          ![metricCov g (fun y => bianchiTopGradient g w y) x (X x),U x]) := by
  rw [bianchiHorizontalTestField_lowered, bianchi_scalar_covector_derivative,
    bianchi_partial_covector_derivative, partialEval0SField_apply, tensor0S_curry_apply_cons]
  rfl

end RicciFlow.VolumeDichotomy
