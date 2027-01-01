/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric

/-! # The second gradient-covector jet is the actual first Ricci jet -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
/-- The metric itself has zero actual covariant tensor derivative. -/
theorem top_bound_metric_covariant_zero (g : SmoothRiemannianMetric I M) :
    metricNabla0S g (metricTensorField g) = 0 := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 3 x
  intro v
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v 0)
  have hv : Fin.cons (X x) (fun i : Fin 2 => v i.succ) = v := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hX
    · rfl
  rw [metricNabla0S_apply,← hv,totalNabla0SFun_apply_section]
  rw [nabla_metric_zero (metricCov g) g (leviCivitaConnectionOfMetric_isMetricCompatible g) X x]
  rfl


/-- The potential Hessian equation is an equality of the genuine lowered
covariant jets, not a coordinate or frame derivative estimate. -/
theorem soliton_gradient_covector_first_jet
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g f 1) :
    let G : SmoothTangentField (I := I) (M := M) :=
      ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
    metricNabla0S g (partialEval0SField (metricTensorField g) G) =
      (1/2 : ℝ) • metricTensorField g - metricRicci g := by
  intro G
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,metricNabla_lowered_field_apply]
  have hs := hsol x (v 0) (v 1)
  rw [hessFun_eq_cov_grad g f.contMDiff] at hs
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    metricTensorField_apply, metricRicci_apply]
  change g.inner x (metricCov g (gradFun g f) x (v 0)) (v 1) = _
  have hr : metricRicciAt g x ![v 0,v 1] = ricciTensor g x (v 0) (v 1) := by
    convert metricRicciAt_apply_eq_ricciTensor g x (v 0) (v 1) using 1
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hr]
  change g.inner x (LeviCivita g (fun y => gradFun g f y) x (v 0)) (v 1) = _
  linarith only [hs]

/-- No third potential-derivative bound is postulated: it is exactly the
first derivative of Ricci, by differentiating the actual soliton equation. -/
theorem soliton_gradient_covector_second_jet
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g f 1) :
    let G : SmoothTangentField (I := I) (M := M) :=
      ⟨gradFun g f,gradFun_contMDiff_total g f.contMDiff⟩
    metricNabla0S g (metricNabla0S g (partialEval0SField (metricTensorField g) G)) =
      -metricNabla0S g (metricRicci g) := by
  intro G
  rw [soliton_gradient_covector_first_jet g f hsol,metricNabla0S_sub,metricNabla0S_smul,
    top_bound_metric_covariant_zero]
  simp only [smul_zero,zero_sub]

end RicciFlow.VolumeDichotomy
