/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialPatchError

/-! # Compact signed-ray estimates from the actual geometric error -/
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

/-- Compact tests automatically make the actual signed-ray error integrable. -/
theorem axialRayError_integrable (g : SmoothRiemannianMetric I M)
    (f b ψ : C^∞⟮I, M; ℝ⟯) (n : SmoothTangentField (I := I) (M := M)) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ)) :
    Integrable (axialRayError g f n b ψ T) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let F : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g f, gradFun_contMDiff_total g f.contMDiff⟩
  have hric : ContMDiff I 𝓘(ℝ) ∞ (fun x => ricciTensor g x (n x) (n x)) := by
    intro x
    have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRicci g) ![n,n] x
    have heq (y : M) : metricRicci g y (fun a => (![n,n] a) y) =
        ricciTensor g y (n y) (n y) := by
      have hv : (fun a => (![n,n] a) y) = vec2 (n y) (n y) := by
        funext a; fin_cases a <;> rfl
      simpa only [metricRicci_apply, hv] using
        metricRicciAt_apply_eq_ricciTensor g y (n y) (n y)
    simpa only [heq] using hh
  have hp := DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g F (axialYanoFlux g n)
  have hc : Continuous (axialRayError g f n b ψ T) :=
    (ψ.contMDiff.mul ((b.contMDiff.sub hric).add (contMDiff_const.mul hp))).continuous.mul
      (gaussianSmoothWeight f T).contMDiff.continuous
  have hs : HasCompactSupport (axialRayError g f n b ψ T) := hψ.mul_right.mul_right
  exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc hs

/-- A compact signed-ray estimate, obtained from weak Yano testing and an
absolute bound on its actual normal/Gaussian error density. -/
theorem integral_axialRayDensity_abs_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f b ψ : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ)) (envelope : M → ℝ)
    (he : Integrable envelope (riemannianVolumeMeasure (I := I) (M := M) g))
    (hbound : ∀ x, |axialRayError g f n b ψ T x| ≤ envelope x) :
    |∫ x, axialRayDensity g f n b ψ T x ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      ∫ x, envelope x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hi := axialRayError_integrable g f b ψ n T hψ
  rw [(integral_axialRayDensity_eq_error g f ψ n b T hψ hi).2]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs he (ae_of_all _ hbound))

end RicciFlow.VolumeDichotomy
