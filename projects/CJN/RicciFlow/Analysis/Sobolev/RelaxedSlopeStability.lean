/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeCalculus

/-!
# Stability of canonical relaxed slopes in the energy seminorm

The actual sum and difference rules give the pointwise reverse triangle bound
for canonical slopes. Its L2 norm bound and the exact energy-norm identity
imply strong convergence of canonical slopes when the energy of the function
differences tends to zero. No finite total measure is required, and no
quadraticity or linear gradient map is assumed.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem cheegerEnergy_sub_ne_top {μ : Measure X} {u v : Lp ℝ 2 μ}
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    cheegerEnergy μ (u-v) ≠ ∞ :=
  ((minimalRelaxedSlope_spec u hu).1.sub (minimalRelaxedSlope_spec v hv).1).cheegerEnergy_ne_top

theorem minimalRelaxedSlope_norm_sq {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) :
    ‖minimalRelaxedSlope u hu‖^2 = 2 * (cheegerEnergy μ u).toReal := by
  have h := congrArg ENNReal.toReal (minimalRelaxedSlope_spec u hu).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (sq_nonneg _)] at h
  linarith

end MeasureTheory
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem abs_sub_minimalRelaxedSlope_le {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    |minimalRelaxedSlope u hu - minimalRelaxedSlope v hv| ≤
      minimalRelaxedSlope (u-v) (cheegerEnergy_sub_ne_top hu hv) := by
  let G := minimalRelaxedSlope u hu
  let H := minimalRelaxedSlope v hv
  let W := minimalRelaxedSlope (u-v) (cheegerEnergy_sub_ne_top hu hv)
  have huW : IsRelaxedSlope μ u (H+W) := by
    have hh := (minimalRelaxedSlope_spec v hv).1.add
      (minimalRelaxedSlope_spec (u-v) (cheegerEnergy_sub_ne_top hu hv)).1
    convert hh using 1
    abel
  have hvW : IsRelaxedSlope μ v (G+W) := by
    have hh := (minimalRelaxedSlope_spec u hu).1.sub
      (minimalRelaxedSlope_spec (u-v) (cheegerEnergy_sub_ne_top hu hv)).1
    simpa only [sub_sub_cancel] using hh
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [(Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le u hu huW),
    (Lp.coeFn_le _ _).mpr (minimalRelaxedSlope_le v hv hvW),
    Lp.coeFn_add H W, Lp.coeFn_add G W, Lp.coeFn_abs (G-H), Lp.coeFn_sub G H]
      with x hu' hv' ha hb hc hd
  rw [ha, Pi.add_apply] at hu'
  rw [hb, Pi.add_apply] at hv'
  rw [hc, hd, Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_sub_minimalRelaxedSlope_le {μ : Measure X} (u v : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞) :
    ‖minimalRelaxedSlope u hu - minimalRelaxedSlope v hv‖ ≤
      ‖minimalRelaxedSlope (u-v) (cheegerEnergy_sub_ne_top hu hv)‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (minimalRelaxedSlope_nonneg (u-v) (cheegerEnergy_sub_ne_top hu hv))]
  exact abs_sub_minimalRelaxedSlope_le u v hu hv

theorem tendsto_minimalRelaxedSlope_of_energy_sub_tendsto_zero
    {μ : Measure X} (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (hu : ∀ n, cheegerEnergy μ (u n) ≠ ∞) (hv : cheegerEnergy μ v ≠ ∞)
    (hlim : Tendsto (fun n => cheegerEnergy μ (u n - v)) atTop (𝓝 0)) :
    Tendsto (fun n => minimalRelaxedSlope (u n) (hu n)) atTop
      (𝓝 (minimalRelaxedSlope v hv)) := by
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim
  have hsq : Tendsto (fun n =>
      ‖minimalRelaxedSlope (u n - v) (cheegerEnergy_sub_ne_top (hu n) hv)‖^2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [minimalRelaxedSlope_norm_sq, ENNReal.toReal_zero, mul_zero,
      Function.comp_def] using hreal.const_mul 2
  have hn : Tendsto (fun n =>
      ‖minimalRelaxedSlope (u n - v) (cheegerEnergy_sub_ne_top (hu n) hv)‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_sub_minimalRelaxedSlope_le (u n) v (hu n) hv) hn

end MeasureTheory
