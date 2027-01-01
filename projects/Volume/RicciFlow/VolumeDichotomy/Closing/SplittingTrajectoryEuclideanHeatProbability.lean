/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatSemigroup
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatUnique
import RicciFlow.Analysis.Heat.BlowUpMoments

/-! # Gaussian identification for the actual Euclidean heat density

The same positive heat density represents every supplied probability row.
The convolution law is proved from the PDE, rather than retained as a
hypothesis. All bounded spatial jets concern strictly positive ages.
-/
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

omit [Nontrivial V] [FiniteDimensional ℝ V] in
/-- A fixed Gaussian test identifies a subprobability convolution solution
from its actual neighborhood concentration. The native fixed-test theorem
avoids any unproved finite-variance or global probability normalization. -/
theorem euclidean_heat_eq_gaussian_of_subprobability_convolution_and_concentration
    (μ : ℝ → Measure V) (p : V) (v : ℝ → V → ℝ)
    (hupper : ∀ᶠ σ in 𝓝[>] (0 : ℝ), μ σ univ ≤ 1)
    (hconcentration : ∀ U ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ σ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 - ε) ≤ μ σ U)
    {t : ℝ} (ht : 0 < t) (x : V)
    (hcontinuous : ContinuousAt (fun r => v r x) t)
    (hconvolution : ∀ σ : ℝ, 0 < σ →
      v (t + σ) x = ∫ y, heatKernel t (x - y) ∂μ σ) :
    v t x = heatKernel t (x - p) := by
  let f := euclideanHeatKernelTest t ht x
  have htest := RicciFlow.Analysis.Heat.BlowUp.tendsto_integral_of_forall_mem_nhds
    hupper hconcentration f.continuous.measurable
    (fun y => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    f.continuous.continuousAt
  have hright : Tendsto (fun σ => v (t + σ) x) (𝓝[>] (0 : ℝ))
      (𝓝 (heatKernel t (x - p))) := by
    have heq : (fun σ => v (t + σ) x) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun σ => ∫ y, f y ∂μ σ) := by
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact hconvolution σ hσ
    simpa only [f, euclideanHeatKernelTest, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk] using htest.congr' heq.symm
  have htime : Tendsto (fun σ : ℝ => t + σ) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have hc : Continuous (fun σ : ℝ => t + σ) := continuous_const.add continuous_id
    simpa only [add_zero] using ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique (hcontinuous.tendsto.comp htime) hright

/-- The actual probability heat density is the Gaussian once its probability
rows converge to the terminal Dirac mass and its positive-age bounded jets
solve heat. -/
theorem euclidean_heat_density_eq_gaussian_of_bounded_jets_and_dirac_trace
    (μ : ℝ → ProbabilityMeasure V) (p : V)
    (u dtU : ℝ → BoundedContinuousFunction V ℝ)
    (du : ℝ → BoundedContinuousFunction V (V →L[ℝ] ℝ))
    (d2u : ℝ → BoundedContinuousFunction V (V →L[ℝ] V →L[ℝ] ℝ))
    (hcontinuous : ContinuousOn u (Ioi 0))
    (htime : ∀ r : ℝ, 0 < r → HasDerivAt u (dtU r) r)
    (hspace : ∀ r : ℝ, 0 < r → ∀ y, HasFDerivAt (u r : V → ℝ) (du r y) y)
    (hspace2 : ∀ r : ℝ, 0 < r → ∀ y,
      HasFDerivAt (du r : V → V →L[ℝ] ℝ) (d2u r y) y)
    (hheat : ∀ r : ℝ, 0 < r → dtU r = coreLap (d2u r))
    (hnonnegative : ∀ r : ℝ, 0 < r → ∀ y, 0 ≤ u r y)
    (hrepresentation : ∀ r : ℝ, 0 < r → (μ r : Measure V) =
      volume.withDensity (fun y => ENNReal.ofReal (u r y)))
    (htrace : Tendsto μ (𝓝[>] (0 : ℝ))
      (𝓝 (⟨Measure.dirac p, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure V)))
    {t : ℝ} (ht : 0 < t) (x : V) :
    u t x = heatKernel t (x - p) := by
  have hcu (r : ℝ) (hr : 0 < r) : ContinuousAt u r :=
    hcontinuous.continuousAt (isOpen_Ioi.mem_nhds hr)
  apply euclidean_heat_eq_gaussian_of_convolution_and_dirac_trace μ
    (fun r y => u r y) p htrace ht x
  · exact (BoundedContinuousFunction.evalCLM ℝ x).continuous.continuousAt.comp (hcu t ht)
  · intro σ hσ
    have h := euclidean_heat_eq_heatScaled_of_bounded_jets (by linarith : σ < t + σ)
      u dtU du d2u
      (fun r hr => htime r (hσ.trans hr.1))
      (fun r hr => hspace r (hσ.trans hr.1))
      (fun r hr => hspace2 r (hσ.trans hr.1))
      (fun r hr => hheat r (hσ.trans hr.1)) (hcu σ hσ) (hcu (t + σ) (by linarith)) x
    rw [add_sub_cancel_right] at h
    rw [h, heatScaled_eq_integral_kernel_mul ht]
    rw [hrepresentation σ hσ,
      integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (hnonnegative σ hσ y), smul_eq_mul, mul_comm]

end RicciFlow.VolumeDichotomy.Closing
