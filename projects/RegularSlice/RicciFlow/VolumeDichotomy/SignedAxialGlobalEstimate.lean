/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalRay

/-! # Compact estimates for the invariant global axial flux -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact testing automatically supplies global invariant-error integrability. -/
theorem axialGlobalRayError_integrable (g : SmoothRiemannianMetric I M)
    (f r b ψ : C^∞⟮I, M; ℝ⟯) (X : SmoothTangentField (I := I) (M := M)) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ)) :
    Integrable (axialGlobalRayError g f X r b ψ T)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let F : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f, gradFun_contMDiff_total g f.contMDiff⟩
  have hp := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g F X
  have hc : Continuous (axialGlobalRayError g f X r b ψ T) :=
    (ψ.contMDiff.mul ((b.contMDiff.sub r.contMDiff).add
      (contMDiff_const.mul hp))).continuous.mul
        (gaussianSmoothWeight f T).contMDiff.continuous
  have hs : HasCompactSupport (axialGlobalRayError g f X r b ψ T) := hψ.mul_right.mul_right
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc hs

/-- Gaussian testing is applied once to the global invariant flux, so local
changes of orientation introduce no partition derivative errors. -/
theorem integral_axialGlobalRayDensity_abs_le
    (g : SmoothRiemannianMetric I M) (f r b ψ : C^∞⟮I, M; ℝ⟯)
    (X : SmoothTangentField (I := I) (M := M)) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ)) (envelope : M → ℝ)
    (he : Integrable envelope (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ x, |axialGlobalRayError g f X r b ψ T x| ≤ envelope x) :
    |∫ x, axialGlobalRayDensity g f X r b ψ T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, envelope x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hi := axialGlobalRayError_integrable g f r b ψ X T hψ
  rw [(integral_axialGlobalRayDensity_eq_error g f ψ X r b T hψ hi).2]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs he (ae_of_all _ hbound))

end RicciFlow.VolumeDichotomy
