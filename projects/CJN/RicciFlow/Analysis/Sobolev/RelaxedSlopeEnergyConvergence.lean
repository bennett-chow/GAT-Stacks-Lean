/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeConvergence
import RicciFlow.Analysis.Sobolev.RelaxedSlopeEnergyStability

/-!
# Uniform convergence of canonical relaxed-slope energy measures

A quantitative L2 restriction estimate controls the difference of energy masses
uniformly over measurable sets. Exact scalar and Cheeger-energy convergence
therefore gives uniform convergence on these sets, without boundary-nullness,
finite original measure, properness or quadraticity assumptions.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Strong scalar and exact energy convergence give L1 convergence of the
actual squared canonical slopes, without quadraticity or properness. -/
theorem tendsto_integral_abs_slope_sq_sub_of_energy_convergence {μ : Measure X}
    (v : ℕ → Lp ℝ 2 μ) (hv : ∀ n, cheegerEnergy μ (v n) ≠ ∞)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => cheegerEnergy μ (v n)) atTop (𝓝 (cheegerEnergy μ u))) :
    Tendsto (fun n => ∫ x,
      |minimalRelaxedSlope (v n) (hv n) x ^ 2 - minimalRelaxedSlope u hu x ^ 2| ∂μ)
      atTop (𝓝 (0 : ℝ)) := by
  have hG := tendsto_minimalRelaxedSlope_of_energy_convergence v hv u hu hlim hE
  have hd := tendsto_iff_norm_sub_tendsto_zero.mp hG
  have hb : Tendsto (fun n => ‖minimalRelaxedSlope (v n) (hv n) -
      minimalRelaxedSlope u hu‖ *
        (‖minimalRelaxedSlope (v n) (hv n)‖ + ‖minimalRelaxedSlope u hu‖))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hd.mul (hG.norm.add_const ‖minimalRelaxedSlope u hu‖)
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
    (fun n => Lp.integral_abs_sq_sub_le _ _) hb

/-- Energy measure masses converge uniformly over all measurable sets. -/
theorem uniform_relaxedSlopeEnergyMeasure_convergence {μ : Measure X}
    (v : ℕ → Lp ℝ 2 μ) (hv : ∀ n, cheegerEnergy μ (v n) ≠ ∞)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => cheegerEnergy μ (v n)) atTop (𝓝 (cheegerEnergy μ u))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : Set X, MeasurableSet s →
      |(relaxedSlopeEnergyMeasure (v n) (hv n) s).toReal -
        (relaxedSlopeEnergyMeasure u hu s).toReal| < ε := by
  have hd := tendsto_integral_abs_slope_sq_sub_of_energy_convergence v hv u hu hlim hE
  intro ε hε
  filter_upwards [hd.eventually (Iio_mem_nhds hε)] with n hn
  intro s hs
  exact (abs_relaxedSlopeEnergyMeasure_sub_le (v n) u (hv n) hu hs).trans_lt hn
/-- Exact finite-energy convergence gives convergence of the canonical energy
measure on every measurable set, including sets with nonzero boundary mass. -/
theorem tendsto_relaxedSlopeEnergyMeasure_apply {μ : Measure X}
    (v : ℕ → Lp ℝ 2 μ) (hv : ∀ n, cheegerEnergy μ (v n) ≠ ∞)
    (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞)
    (hlim : Tendsto v atTop (𝓝 u))
    (hE : Tendsto (fun n => cheegerEnergy μ (v n)) atTop (𝓝 (cheegerEnergy μ u)))
    {s : Set X} (hs : MeasurableSet s) :
    Tendsto (fun n => relaxedSlopeEnergyMeasure (v n) (hv n) s) atTop
      (𝓝 (relaxedSlopeEnergyMeasure u hu s)) := by
  have hr : Tendsto (fun n => (relaxedSlopeEnergyMeasure (v n) (hv n) s).toReal) atTop
      (𝓝 ((relaxedSlopeEnergyMeasure u hu s).toReal)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_relaxedSlopeEnergyMeasure_convergence v hv u hu hlim hE ε hε]
      with n hn
    simpa only [Real.dist_eq] using hn s hs
  have hh := ENNReal.tendsto_ofReal hr
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
end MeasureTheory
