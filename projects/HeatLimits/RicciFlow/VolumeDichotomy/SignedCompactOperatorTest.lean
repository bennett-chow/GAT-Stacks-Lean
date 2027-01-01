/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedEigenTraceWeight
import RicciFlow.VolumeDichotomy.GaussianExhaustion
import RicciFlow.VolumeDichotomy.ScalarCompactTestAdjoint

/-! # Testing the classical differential inequality on the regularized weight -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

variable [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Against a compact radial Gaussian test, a smooth regularized weight can be
estimated by its classical differential operator. The weight may have unbounded
support, and its second derivatives need no global integrability assumption. -/
theorem signed_compact_radial_operator_identity
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (V : M → ℝ) (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ V) (T : ℝ) (l : ℕ) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
    (∫ x, V x * calibrationAdjoint g f ψ x ∂μ) =
      ∫ x, ((1-metricScalarAt g x)*V x - signedScalarDriftAt g f V x)*ψ x ∂μ := by
  intro μ ψ
  let U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨V,hV⟩
  have hcomp : HasCompactSupport (ψ : M → ℝ) := gaussianRadialSmoothTest_compactSupport
    hn hdim gaussianExhaustionCutoff gaussianExhaustionCutoff.contDiff
    (fun _ hz => gaussianExhaustionCutoff_vanishes hz) T (by positivity)
  calc
    _ = ∫ x, calibrationOperator g f U x * ψ x ∂μ :=
      (integral_calibrationOperator_mul_eq_of_test_compact g f U ψ hcomp).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => congrArg (fun z : ℝ => z*ψ x)
        (calibrationOperator_eq_of_smooth_germ g f U hV.contMDiffAt Filter.EventuallyEq.rfl)

end RicciFlow.VolumeDichotomy
