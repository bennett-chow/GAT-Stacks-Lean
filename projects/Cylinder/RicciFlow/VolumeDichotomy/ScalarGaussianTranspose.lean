/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailExhaustion
import RicciFlow.VolumeDichotomy.ScalarCompactTestAdjoint

/-! # Ordinary Gaussian integrals equal the distributional transpose

The ordinary calibration density is assumed integrable in this theorem only.
Compact adjoint tests identify its Gaussian integral with the established
transpose pairing by radial dominated convergence.
-/
noncomputable section
open MeasureTheory Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For an integrable genuine calibration density, the literal Gaussian
integral agrees with the distributional transpose. Compact support of the
weight itself is not required. -/
theorem integral_calibrationOperator_eq_transposePairing
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (W : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (hQ : Integrable (fun x => calibrationOperator g f W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hW : Integrable (fun x => W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hfW : Integrable (fun x => f x * W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g))
    (hSW : Integrable (fun x => metricScalarAt g x * W x * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g)) :
    (∫ x, calibrationOperator g f W x * gaussianWeight (f : M → ℝ) T x
      ∂riemannianVolumeMeasure I M g) =
    transposePairing (riemannianVolumeMeasure I M g) (f : M → ℝ)
      (metricScalarAt g) (W : M → ℝ) T := by
  symm
  apply transposePairing_eq_of_radial_density_exhaustion
    (riemannianVolumeMeasure I M g) (f : M → ℝ) (metricScalarAt g)
    (W : M → ℝ) (calibrationOperator g f W) T
    f.contMDiff.continuous.measurable hW hfW hSW hQ (fun _ => 0) tendsto_const_nhds
  intro n
  let φ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff T (n+1 : ℕ)
  have hφ : HasCompactSupport (φ : M → ℝ) :=
    gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
      gaussianExhaustionCutoff.contDiff (fun _ hz => gaussianExhaustionCutoff_vanishes hz)
      T (by positivity)
  calc
    _ = ∫ x, W x * calibrationAdjoint g f φ x ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards with x
      rw [calibrationAdjoint_gaussianRadialSmoothTest hn hdim]
    _ = ∫ x, calibrationOperator g f W x * φ x ∂riemannianVolumeMeasure I M g :=
      (integral_calibrationOperator_mul_eq_of_test_compact g f W φ hφ).symm
    _ = _ := by
      rw [add_zero]
      apply integral_congr_ae
      filter_upwards with x
      change calibrationOperator g f W x *
        (gaussianExhaustionCutoff (f x / (n+1 : ℕ)) * gaussianWeight (f : M → ℝ) T x) = _
      ring

end RicciFlow.VolumeDichotomy
