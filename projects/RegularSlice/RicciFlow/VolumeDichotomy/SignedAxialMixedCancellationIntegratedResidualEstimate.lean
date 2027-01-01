/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationIntegratedResidual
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

/-- Compact Gaussian testing bounds the actual physical residual by the
original signed-core mixed term and the true ray error envelope. -/
theorem integral_axialMixedPhysicalDensity_sub_mixed_abs_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν n : SmoothTangentField (I := I) (M := M))
    (w b om ζ m : C^∞⟮I, M; ℝ⟯) (k T : ℝ)
    (hm : HasCompactSupport (m : M → ℝ))
    (hgeom : ∀ x ∈ tsupport (m : M → ℝ),
      g.inner x (ν x) (ν x) = 1 ∧
      ((fun y => g.inner y (n y) (n y)) =ᶠ[𝓝 x] fun _ => 1) ∧
      g.inner x (ν x) (n x) = 0 ∧ w x ≠ 0 ∧ w x - b x / 2 ≠ 0 ∧
      ((om : M → ℝ) =ᶠ[𝓝 x] fun y => 4 * (w y) ^ 2 - k * b y / w y) ∧
      ((ζ : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)))
    (B : M → ℝ) (hB : Integrable B (riemannianVolumeMeasure (I := I) (M := M) g))
    (he : ∀ x, |axialRayError g f n b (m * om : C^∞⟮I, M; ℝ⟯) T x| ≤ B x) :
    |(∫ x, axialMixedPhysicalDensity g f ν n w b om ζ m k T x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, 4*m x*g.inner x (gradFun g w x) (gradFun g b x)*
        gaussianWeight (f : M → ℝ) T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g))| ≤
      ∫ x, B x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [(integral_axialMixedPhysicalDensity_eq_error g f ν n w b om ζ m k T hm hgeom).2,
    add_sub_cancel_right]
  have hi := axialRayError_integrable g f b (m * om) n T hm.mul_right
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs hB (ae_of_all _ he))

end RicciFlow.VolumeDichotomy
