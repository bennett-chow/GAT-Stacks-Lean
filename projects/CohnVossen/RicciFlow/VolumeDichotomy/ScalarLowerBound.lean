/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.UniformScalar
import RicciFlow.VolumeDichotomy.Dichotomy
import RicciFlow.VolumeDichotomy.ScalarDuhamel
import RicciFlow.VolumeDichotomy.KernelMeasurability

/-! # The scalar lower bound from positive heat comparison and Li–Wang

The pole-indexed Markov kernels represent the chosen minimal conjugate kernels.
Their values at nonnegative source times can be extended by point masses.
All integrations and comparison tests use past times. The only curvature-radius
inputs are the fixed-model regularity theorem and zero-AVR radius exclusion.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Appendix A, uniform scalar lower bound. A zero volume-ratio limit at one
center suffices. The comparison and radius assumptions use the same model,
kernels and tolerance. No bounded-curvature hypothesis is required. -/
theorem scalar_lower_bound_of_zero_avr_at_center
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : M, m ≤ metricScalarAt g x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  have hk := fixedModelKernelInputs_of_positiveSourceComparison hn (fun x t => κ x t)
    (fun x t => inferInstanceAs (IsProbabilityMeasure (κ x t))) hcompare
    (kernelDefectTimeMeasurability_of_kernel hn (fun x t => κ x t) κ (fun _ _ _ => rfl))
  obtain ⟨ε, hε, hε1, hregular⟩ := hreg
  exact uniform_scalar_lower_bound_of_zero_avr hn hdim _ hk hε hε1 hregular hexclude
    (ballVolumeRatioLimit_all_centers hn hzero)

/-- Volume dichotomy with the zero-AVR scalar lower bound supplied by Appendix A. -/
theorem volumeDichotomy_of_calibration_and_positive_heat_comparison
    (h : FourDimensionalShrinker g f) (havr : ∃ (o : M) (L : ℝ), BallVolumeRatioLimit g o L)
    (hball : LiWangBallMomentStatement g f)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement h.normalized (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement h.normalized)
    (hcal : (∀ o, BallVolumeRatioLimit g o 0) → CalibrationStatement g f) :
    VolumeDichotomyConclusion g := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  obtain ⟨o, L, ho⟩ := havr
  exact volumeDichotomy_of_zero_avr_estimates h ⟨o, L, ho⟩ hball
    (fun hz => scalar_lower_bound_of_zero_avr_at_center h.normalized h.dimension
      (hz o) κ hcompare hreg hexclude) hcal

end RicciFlow.VolumeDichotomy
