/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointPairing
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# ConjugateProbability

Actual smooth conjugate heat probability families and expectation transport. The density is
linked to the canonical moving volume. Transport is proved using actual adjoint pairing and
endpoint continuity; no transport law is assumed.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual smooth nonnegative conjugate heat probability family. The density
and probability measures are linked by the canonical moving Riemannian volume.
No transport law or variance estimate is included among the fields. -/
structure IsConjugateHeatProbability (g : ℝ → SmoothRiemannianMetric I M)
    (a b : ℝ) (k : ℝ → M → ℝ) (ν : ℝ → ProbabilityMeasure M) : Prop where
  continuous : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ univ)
  smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
    (Function.uncurry k) (Ioo a b ×ˢ univ)
  nonnegative : ∀ r ∈ Icc a b, ∀ y, 0 ≤ k r y
  measure_eq : ∀ r ∈ Icc a b, (ν r : Measure M) =
    (sliceVolume g r).withDensity (fun y => ENNReal.ofReal (k r y))
  equation : ∀ r ∈ Ioo a b, ∀ y,
    HasDerivAt (fun q => k q y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1/2) * traceTimeDerivMetric I g r y * k r y) r

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
  {k : ℝ → M → ℝ} {ν : ℝ → ProbabilityMeasure M}

theorem IsConjugateHeatProbability.integral_eq_density
    (hν : IsConjugateHeatProbability g a b k ν) {r : ℝ} (hr : r ∈ Icc a b)
    (φ : M → ℝ) :
    (∫ y, φ y ∂(ν r : Measure M)) = ∫ y, φ y * k r y ∂sliceVolume g r := by
  have hc : Continuous (k r) := hν.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨hr,mem_univ y⟩)
  rw [hν.measure_eq r hr,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hν.nonnegative r hr y),smul_eq_mul,mul_comm]

theorem IsConjugateHeatProbability.continuousOn_moving_integral
    (hν : IsConjugateHeatProbability g a b k ν) (hg : MetricFamilyLocallySmoothOn g a b)
    {w : ℝ → M → ℝ} (hw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun r => ∫ y, w r y ∂(ν r : Measure M)) (Icc a b) := by
  have hc := continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).continuousOn)
    (fun r y => w r y * k r y) (hw.mul hν.continuous) isCompact_univ
    (fun _ _ _ h => (h (mem_univ _)).elim)
  exact hc.congr (fun r hr => hν.integral_eq_density hr (w r))

variable [I.Boundaryless]
/-- Actual heat/adjoint pairing is constant through the two continuous endpoints.
Only strict-interior derivatives are used. -/
theorem IsConjugateHeatProbability.integral_heatSolution_constant
    (hν : IsConjugateHeatProbability g a b k ν) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a ≤ b) {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry w) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hheat : ∀ r ∈ Ioo a b, ∀ y,
      HasDerivAt (fun q => w q y) (sliceLaplacian g r (w r) y) r) :
    (∫ y, w b y ∂(ν b : Measure M)) = ∫ y, w a y ∂(ν a : Measure M) := by
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun q => ∫ y, w q y ∂(ν q : Measure M)) 0 r := by
    have hh := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
        (fun p hp => ⟨Ioo_subset_Icc_self hp.1,hp.2⟩)) hw hν.smooth (hν.equation r hr)
    have hz : (∫ y, (deriv (fun q => w q y) r -
        laplacian (LeviCivita (g r)) (g r) (w r) y) * k r y ∂riemannianMeasureFamily g r) = 0 := by
      have he (y : M) := (hheat r hr y).deriv
      simp only [sliceLaplacian] at he
      simp only [he,sub_self,zero_mul,integral_zero]
    change HasDerivAt (fun q => ∫ y, w q y * k q y ∂sliceVolume g q) _ r at hh
    rw [hz] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
    exact hν.integral_eq_density (Ioo_subset_Icc_self hq) (w q)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hν.continuousOn_moving_integral hg hwc) hd intervalIntegrable_const
  simpa only [intervalIntegral.integral_zero,sub_eq_zero] using h.symm

theorem IsConjugateHeatProbability.kernelEvolution_transport
    (hν : IsConjugateHeatProbability g a b k ν) (hg : MetricFamilyLocallySmoothOn g a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    (∫ y, φ y ∂(ν a : Measure M)) =
      ∫ y, kernelEvolution g K a φ b y ∂(ν b : Measure M) := by
  have h := hν.integral_heatSolution_constant hg hab.le
    ((hK.smoothPositiveTimeData a ⟨le_rfl,hab⟩ φ hφ).mono
      (Set.prod_mono_left Ioo_subset_Ioc_self))
    (hK.solvesContinuousData a ⟨le_rfl,hab⟩ φ hφ).continuous
    (hK.solvesContinuousData a ⟨le_rfl,hab⟩ φ hφ).equation
  simpa only [kernelEvolution_self] using h.symm
end RicciFlow.Analysis.Heat.Evolving
