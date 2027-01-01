/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationDensity
import RicciFlow.VolumeDichotomy.SignedAxialRayEstimate

/-! # Compact integrated residual for the actual mixed signed-ray density -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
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

/-- The core+ray density, with every first-order mixed term replaced by the
actual Bianchi residual. This definition uses the globally smooth left side;
the density theorem identifies its geometric operands on each local patch. -/
def axialMixedCompactDensity (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (n : SmoothTangentField (I := I) (M := M))
    (w b om m : C^∞⟮I, M; ℝ⟯) (T : ℝ) (x : M) : ℝ :=
  axialRayDensity g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x +
    4*m x*g.inner x (gradFun g w x) (gradFun g b x)*gaussianWeight (f : M → ℝ) T x

/-- Compact testing of the actual mixed density has only the original ray
error left. Integrability of the mixed derivative follows from smoothness
and compact support rather than being supplied by the caller. -/
theorem integral_axialMixedCompactDensity_eq_error [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (w b om m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) :
    Integrable (axialMixedCompactDensity g f n w b om m T)
      (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, axialMixedCompactDensity g f n w b om m T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      (∫ x, axialRayError g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ∫ x, 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
        gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hmo : HasCompactSupport (m * om : C^∞⟮I, M; ℝ⟯) := hm.mul_right
  have he := axialRayError_integrable g f b (m*om) n T hmo
  obtain ⟨hi, hid⟩ := integral_axialRayDensity_eq_error g f (m*om) n b T hmo he
  let W : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g w, gradFun_contMDiff_total g w.contMDiff⟩
  let B : SmoothTangentField (I := I) (M := M) :=
    ⟨gradFun g b, gradFun_contMDiff_total g b.contMDiff⟩
  have hc : Continuous (fun x => 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
      gaussianWeight (f : M → ℝ) T x) :=
    ((continuous_const.mul m.contMDiff.continuous).mul
      (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g W B).continuous).mul
        (gaussianSmoothWeight f T).contMDiff.continuous
  have hs : HasCompactSupport (fun x => 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
      gaussianWeight (f : M → ℝ) T x) := (hm.mul_left).mul_right.mul_right
  have hj := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hc hs
  refine ⟨hi.add hj, ?_⟩
  change (∫ x, axialRayDensity g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x +
    4*m x*g.inner x (gradFun g w x) (gradFun g b x)*gaussianWeight (f : M → ℝ) T x
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = _
  rw [integral_add hi hj, hid]

/-- The compact integrated mixed residual differs from the original signed-core
mixed term by at most the actual compact signed-ray error envelope. -/
theorem integral_axialMixedCompactDensity_sub_mixed_abs_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (w b om m : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ)) (B : M → ℝ)
    (hB : Integrable B (riemannianVolumeMeasure (I := I) (M := M) g))
    (he : ∀ x, |axialRayError g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x| ≤ B x) :
    |(∫ x, axialMixedCompactDensity g f n w b om m T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
        gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g))| ≤
      ∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [(integral_axialMixedCompactDensity_eq_error g f n w b om m T hm).2,
    add_sub_cancel_right]
  have hi := axialRayError_integrable g f b (m*om) n T hm.mul_right
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs hB (ae_of_all _ he))

end RicciFlow.VolumeDichotomy
