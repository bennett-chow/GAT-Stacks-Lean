/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.GaussianBounds
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.WassersteinOne.PrimalVariance

/-! # Terminal Dirac identification of a Euclidean heat limit

This proves the uniqueness step once the positive-age convolution law has
been obtained from the actual heat equation. It does not assume a Gaussian
profile or exchange a moving-source small-time limit with a source limit.
-/
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The fixed positive-age Euclidean kernel is a bounded continuous test
against every probability law, including its translated pole. -/
def euclideanHeatKernelTest (t : ℝ) (ht : 0 < t) (x : V) : BoundedContinuousFunction V ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => heatKernel t (x - y), by
      unfold heatKernel baseHeat
      fun_prop⟩
    (2 * (((heatScale t) ^ Module.finrank ℝ V)⁻¹ * (baseHeatMass V)⁻¹))
    (by
      intro y z
      rw [Real.dist_eq]
      have hy := heatKernel_nonneg ht (x - y)
      have hz := heatKernel_nonneg ht (x - z)
      have hby := heatKernel_le t (x - y)
      have hbz := heatKernel_le t (x - z)
      change |heatKernel t (x - y) - heatKernel t (x - z)| ≤ _
      apply abs_le.mpr
      constructor <;> linarith)


/-- Vanishing centered second moment gives the actual terminal Dirac trace.
No first-moment or finite-variance hypothesis is added: the native coupling
estimate permits infinite variance away from the limiting ages. -/
theorem probability_tendsto_dirac_of_centered_variance_tendsto_zero
    {A : Type*} {l : Filter A} [l.IsCountablyGenerated]
    (μ : A → ProbabilityMeasure V) (p : V)
    (hvariance : Tendsto (fun i => metricVariance (μ i : Measure V) (Measure.dirac p))
      l (𝓝 0)) :
    Tendsto μ l
      (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure V)) := by
  apply ProbabilityMeasure.tendsto_of_wassersteinOnePrimal_tendsto_zero
  have hp : Tendsto
      (fun i => metricVariance (μ i : Measure V) (Measure.dirac p) ^ (1 / (2 : ℝ)))
      l (𝓝 (0 : ℝ≥0∞)) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 / (2 : ℝ)))).tendsto 0
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < 1 / (2 : ℝ))]
      using h.comp hvariance
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => bot_le) (fun i =>
      ProbabilityMeasure.wassersteinOnePrimal_le_metricVariance_rpow_half (μ i)
        (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure V))

/-- A positive-age convolution law and terminal Dirac trace identify the
actual continuous heat limit with the Euclidean Gaussian. Using `t+σ`
keeps the test kernel at the fixed age `t`, so weak convergence suffices. -/
theorem euclidean_heat_eq_gaussian_of_convolution_and_dirac_trace
    (μ : ℝ → ProbabilityMeasure V) (v : ℝ → V → ℝ) (p : V)
    (htrace : Tendsto μ (𝓝[>] (0 : ℝ))
      (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure V)))
    {t : ℝ} (ht : 0 < t) (x : V)
    (hcontinuous : ContinuousAt (fun r => v r x) t)
    (hconvolution : ∀ σ : ℝ, 0 < σ →
      v (t + σ) x = ∫ y, heatKernel t (x - y) ∂(μ σ : Measure V)) :
    v t x = heatKernel t (x - p) := by
  let f := euclideanHeatKernelTest t ht x
  have hweak :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htrace) f
  change Tendsto (fun σ => ∫ y, f y ∂(μ σ : Measure V)) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ y, f y ∂Measure.dirac p)) at hweak
  simp only [MeasureTheory.integral_dirac] at hweak
  have hright : Tendsto (fun σ => v (t + σ) x) (𝓝[>] (0 : ℝ))
      (𝓝 (heatKernel t (x - p))) := by
    have heq : (fun σ => v (t + σ) x) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun σ => ∫ y, f y ∂(μ σ : Measure V)) := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact hconvolution σ hσ
    simpa only [f, euclideanHeatKernelTest,
      BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] using
      hweak.congr' heq.symm
  have hleft : Tendsto (fun σ => v (t + σ) x) (𝓝[>] (0 : ℝ))
      (𝓝 (v t x)) := by
    have htime : Tendsto (fun σ : ℝ => t + σ) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : Continuous (fun σ : ℝ => t + σ) := continuous_const.add continuous_id
      simpa only [add_zero] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    exact hcontinuous.tendsto.comp htime
  exact tendsto_nhds_unique hleft hright


/-- The centered-variance form used by the Euclidean blowup in Bamler III,
`Thm_NN_in_limit(c)`: the convolution solution is the standard Gaussian. -/
theorem euclidean_heat_eq_gaussian_of_convolution_and_variance
    (μ : ℝ → ProbabilityMeasure V) (v : ℝ → V → ℝ) (p : V)
    (hvariance : Tendsto (fun σ => metricVariance (μ σ : Measure V) (Measure.dirac p))
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {t : ℝ} (ht : 0 < t) (x : V)
    (hcontinuous : ContinuousAt (fun r => v r x) t)
    (hconvolution : ∀ σ : ℝ, 0 < σ →
      v (t + σ) x = ∫ y, heatKernel t (x - y) ∂(μ σ : Measure V)) :
    v t x = heatKernel t (x - p) := by
  exact euclidean_heat_eq_gaussian_of_convolution_and_dirac_trace μ v p
    (probability_tendsto_dirac_of_centered_variance_tendsto_zero μ p hvariance)
    ht x hcontinuous hconvolution

end RicciFlow.VolumeDichotomy.Closing
