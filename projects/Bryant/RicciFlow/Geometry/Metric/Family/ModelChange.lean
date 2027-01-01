/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.ModelChange
import RicciFlow.Geometry.Metric.Family.JointPullback
import DifferentialGeometry.Geometry.Operator.ModelChange
import DifferentialGeometry.Geometry.Curvature.ModelChange

/-! # Joint metric regularity and actual scalar operators under model change -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Metric
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- The actual linear model change preserves joint smoothness on any exact time
set, including its endpoints, without requiring an open time interval. -/
theorem modelChangeMetric_contMDiffOn (e : E ≃L[ℝ] F)
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (A ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e))
      ((I.transContinuousLinearEquiv e).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (modelChangeMetric e (g p.1)).inner p.2⟩ :
        TotalSpace (F →L[ℝ] F →L[ℝ] ℝ) (fun x =>
          TangentSpace (I.transContinuousLinearEquiv e) x →L[ℝ]
            TangentSpace (I.transContinuousLinearEquiv e) x →L[ℝ] ℝ))) (A ×ˢ univ) := by
  apply Family.jointContMDiffOn_of_pullback_inner g A hg
    (fun t => modelChangeMetric e (g t)) (e.toTransContinuousLinearEquiv I M).symm
    (e.toTransContinuousLinearEquiv I M).symm.contMDiff
  intro t _ x v w
  exact Diffeomorph.pullbackMetricCross_inner (g t)
    (e.toTransContinuousLinearEquiv I M).symm x v w

/-- The actual scalar curvature is unchanged by the identity model change. -/
theorem modelChangeMetric_scalar [I.Boundaryless]
    (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt (modelChangeMetric e g) x = metricScalarAt g x :=
  metricScalarAt_transContinuousLinearEquiv g e x

/-- The actual squared metric gradient length is unchanged under identity
model change on the original differentiability class. -/
theorem modelChangeMetric_gradient_energy
    (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    (modelChangeMetric e g).inner x (gradientFun (modelChangeMetric e g) f x)
      (gradientFun (modelChangeMetric e g) f x) =
        g.inner x (gradientFun g f x) (gradientFun g f x) :=
  normGradSqFun_transContinuousLinearEquiv g e f x hf

end RicciFlow.Geometry.Metric
