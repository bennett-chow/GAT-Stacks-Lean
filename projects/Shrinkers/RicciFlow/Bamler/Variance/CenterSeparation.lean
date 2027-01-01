/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterTransport

/-! # Center separation and concentration away from a center -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Wasserstein separation forces center separation up to the two
root second moments. The poles may have different terminal times. -/
theorem IsHnCenter.wassersteinOne_le_dist_add
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t₀ t₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) {x₀ x₁ z₀ z₁ : M}
    (hz₀ : IsHnCenter g K x₀ t₀ s z₀) (hz₁ : IsHnCenter g K x₁ t₁ s z₁) :
    (riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has hz₀.1 ht₀b x₀)
      (conjugateKernelProbability g K hK has hz₁.1 ht₁b x₁)).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t₀ - s)) +
        (riemannianEDistOf (g s) z₀ z₁).toReal +
          Real.sqrt (Hn (Module.finrank ℝ E) * (t₁ - s)) := by
  let μ := conjugateKernelProbability g K hK has hz₀.1 ht₀b x₀
  let ν := conjugateKernelProbability g K hK has hz₁.1 ht₁b x₁
  have h1 := riemannianWassersteinOne_toReal_triangle (g s)
    μ (Measure.dirac z₀).toProbabilityMeasure ν
  have h2 := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z₀).toProbabilityMeasure (Measure.dirac z₁).toProbabilityMeasure ν
  rw [riemannianWassersteinOne_dirac_dirac] at h2
  have h3 := hz₀.wassersteinOne_dirac_le hK has ht₀b
  rw [riemannianWassersteinOne_comm] at h3
  have h4 := hz₁.wassersteinOne_dirac_le hK has ht₁b
  linarith only [h1, h2, h3, h4]

/-- The complement of every positive-radius ball about an actual center
has the stated variance tail. Equal pole and slice times are included. -/
theorem IsHnCenter.compl_ball_mass_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) (hr : 0 < r) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ ≤
      Hn (Module.finrank ℝ E) * (t - s) / r ^ 2 := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have he : riemannianBallOf (g s) z r = Metric.ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_lt_ofReal, dist_comm]
  rw [he]
  exact (real_measure_compl_ball_le_secondMoment_div
    (conjugateKernelProbability g K hK has hz.1 htb x) z hr).trans
      (div_le_div_of_nonneg_right hz.2 (sq_nonneg r))

end RicciFlow.Analysis.Heat.Evolving
