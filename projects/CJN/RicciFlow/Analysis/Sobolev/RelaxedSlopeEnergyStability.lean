/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeEnergyMeasure
import RicciFlow.MeasureTheory.Integral.ScalarL2Approximation

/-!
# Stability of canonical slope energy measures

The squared densities converge in L1 when the energy of function differences
tends to zero. The density error controls the energy masses of every measurable
observation uniformly. These are fixed-space statements and do not establish
varying-space gradient identification or quadraticity.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem integral_sq_eq_norm_sq (u : Lp ℝ 2 μ) :
    (∫ x, u x ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

theorem integral_abs_sq_sub_le (u v : Lp ℝ 2 μ) :
    (∫ x, |u x ^ 2 - v x ^ 2| ∂μ) ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have he : (fun x => |u x ^ 2 - v x ^ 2|) =ᵐ[μ]
      (fun x => |(u-v) x * (u+v) x|) := by
    filter_upwards [coeFn_sub u v, coeFn_add u v] with x hx hy
    simp only [hx, hy, Pi.sub_apply, Pi.add_apply, sq_sub_sq, mul_comm]
  rw [integral_congr_ae he]
  have hcs := integral_abs_mul_le_sqrt_integral_sq (Lp.memLp (u-v)) (Lp.memLp (u+v))
  rw [integral_sq_eq_norm_sq, integral_sq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (norm_add_le u v) (norm_nonneg _))

end MeasureTheory.Lp
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The same density error controls the masses of every measurable observation. -/
theorem abs_relaxedSlopeEnergyMeasure_sub_le {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    {s : Set X} (hs : MeasurableSet s) :
    |(relaxedSlopeEnergyMeasure u hu s).toReal -
      (relaxedSlopeEnergyMeasure v hv s).toReal| ≤
      ∫ x, |minimalRelaxedSlope u hu x ^ 2 - minimalRelaxedSlope v hv x ^ 2| ∂μ := by
  let G := minimalRelaxedSlope u hu
  let H := minimalRelaxedSlope v hv
  have hG := (Lp.memLp G).integrable_sq
  have hH := (Lp.memLp H).integrable_sq
  rw [relaxedSlopeEnergyMeasure_apply u hu hs, relaxedSlopeEnergyMeasure_apply v hv hs,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _),
    ← integral_sub hG.restrict hH.restrict]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun x => abs_nonneg _)) (hG.sub hH).abs)

end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem integral_abs_minimalRelaxedSlope_sq_sub_le {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    (∫ x, |minimalRelaxedSlope u hu x ^ 2 - minimalRelaxedSlope v hv x ^ 2| ∂μ) ≤
      ‖minimalRelaxedSlope (u-v) (cheegerEnergy_sub_ne_top hu hv)‖ *
        (‖minimalRelaxedSlope u hu‖ + ‖minimalRelaxedSlope v hv‖) :=
  (Lp.integral_abs_sq_sub_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_sub_minimalRelaxedSlope_le u v hu hv)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem tendsto_integral_abs_minimalRelaxedSlope_sq_sub_zero {μ : Measure X}
    (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    (hlim : Tendsto (fun n => cheegerEnergy μ (u n - v)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x,
      |minimalRelaxedSlope (u n) (hu n) x ^ 2 - minimalRelaxedSlope v hv x ^ 2| ∂μ)
      atTop (𝓝 0) := by
  let G (n : ℕ) := minimalRelaxedSlope (u n) (hu n)
  let H := minimalRelaxedSlope v hv
  have hg : Tendsto G atTop (𝓝 H) :=
    tendsto_minimalRelaxedSlope_of_energy_sub_tendsto_zero u v hu hv hlim
  have hd : Tendsto (fun n => ‖G n-H‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg
  have hb : Tendsto (fun n => ‖G n-H‖ * (‖G n‖ + ‖H‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hd.mul (hg.norm.add_const ‖H‖)
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _))
    (fun n => Lp.integral_abs_sq_sub_le (G n) H) hb


/-- Difference-energy convergence controls all measurable observation masses
uniformly, rather than only a fixed family of open observations. -/
theorem tendsto_uniform_relaxedSlopeEnergyMeasure_of_energy_sub {μ : Measure X}
    (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    (hlim : Tendsto (fun n => cheegerEnergy μ (u n - v)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ s : Set X, MeasurableSet s →
      |(relaxedSlopeEnergyMeasure (u n) (hu n) s).toReal -
        (relaxedSlopeEnergyMeasure v hv s).toReal| < ε := by
  intro ε hε
  have hh := tendsto_integral_abs_minimalRelaxedSlope_sq_sub_zero u v hu hv hlim
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn
  intro s hs
  exact (abs_relaxedSlopeEnergyMeasure_sub_le (u n) v (hu n) hv hs).trans_lt hn

end MeasureTheory
