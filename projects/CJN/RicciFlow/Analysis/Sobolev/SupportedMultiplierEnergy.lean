/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeEnergyMeasure
import RicciFlow.Analysis.Sobolev.FiniteEnergyConvergence

/-!
# Exact energy of supported local products

A globally finite-energy class vanishing off an open set has the same energy
as its restriction. Multiplication of a local finite-energy class by a bounded
Lipschitz cutoff supported inside that set constructs an actual global class,
with exact local energy and the expected slope norm bound. This is a supported
extension theorem, not an arbitrary boundary zero-extension assertion.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

/-- A globally finite-energy class vanishing outside an open observation has
exactly the energy of its restriction. No boundary trace claim is made. -/
theorem cheegerEnergy_eq_restrict_of_ae_zero_off {μ : Measure X} (u : Lp ℝ 2 μ)
    (hu : cheegerEnergy μ u ≠ ∞) {s : Set X} (hs : IsOpen s)
    (hz : ∀ᵐ x ∂μ, x ∉ s → u x = 0) :
    cheegerEnergy μ u = cheegerEnergy (μ.restrict s) (Lp.restrictL2 μ s u) := by
  rw [cheegerEnergy_open_restrict_eq u hu hs, (minimalRelaxedSlope_spec u hu).2]
  congr 2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hzero := minimalRelaxedSlope_eq_zero_on_level u hu (0 : ℝ)
  rw [← integral_indicator hs.measurableSet]
  apply integral_congr_ae
  filter_upwards [hzero, hz] with x hx hz'
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  · simp only [indicator_of_notMem hxs, hx (hz' hxs), inner_zero_left]

/-- Supported local Lipschitz multiplication has an actual global extension,
with the usual scalar and slope norm bounds. -/
theorem exists_global_supported_lipschitz_product {μ : Measure X} {s : Set X}
    (hs : IsOpen s) (u : Lp ℝ 2 (μ.restrict s))
    (hu : cheegerEnergy (μ.restrict s) u ≠ ∞) (ψ : X →ᵇ ℝ)
    {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hsupp : tsupport (ψ : X → ℝ) ⊆ s) :
    ∃ (v : Lp ℝ 2 μ) (hv : cheegerEnergy μ v ≠ ∞),
      (∀ᵐ x ∂μ, v x = s.indicator (fun x => ψ x * u x) x) ∧
      Lp.restrictL2 μ s v = ψ.mulL2 (μ.restrict s) u ∧
      cheegerEnergy μ v = cheegerEnergy (μ.restrict s) (ψ.mulL2 (μ.restrict s) u) ∧
      ‖minimalRelaxedSlope v hv‖ ≤ ‖ψ‖ * ‖minimalRelaxedSlope u hu‖ + K * ‖u‖ := by
  obtain ⟨w, R, hR, hw, _⟩ :=
    (minimalRelaxedSlope_spec u hu).1.exists_lipschitz_mul_zeroExtend hs.measurableSet ψ hψ hsupp
  let v := Lp.zeroExtend hs.measurableSet w
  have hv : cheegerEnergy μ v ≠ ∞ := hR.cheegerEnergy_ne_top
  have hrepr : ∀ᵐ x ∂μ, v x = s.indicator (fun x => ψ x * u x) x := by
    filter_upwards [Lp.coeFn_zeroExtend hs.measurableSet w,
      (ae_restrict_iff' hs.measurableSet).mp hw] with x hx hy
    rw [show v x = _ from hx]
    by_cases hxs : x ∈ s
    · simp only [indicator_of_mem hxs, hy hxs]
    · simp only [indicator_of_notMem hxs]
  have hr : Lp.restrictL2 μ s v = ψ.mulL2 (μ.restrict s) u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_restrictL2 μ s v, ae_restrict_of_ae hrepr,
      BoundedContinuousFunction.coeFn_mulL2 ψ (μ.restrict s) u,
      ae_restrict_mem hs.measurableSet] with x hx hy hz hxS
    rw [hx, hy, indicator_of_mem hxS, hz]
  have he : cheegerEnergy μ v = cheegerEnergy (μ.restrict s) (ψ.mulL2 (μ.restrict s) u) := by
    rw [← hr]
    apply cheegerEnergy_eq_restrict_of_ae_zero_off v hv hs
    filter_upwards [hrepr] with x hx hxs
    rw [hx, indicator_of_notMem hxs]
  refine ⟨v, hv, hrepr, hr, he, ?_⟩
  have hlocal := minimalRelaxedSlope_norm_lipschitz_mul_le u hu ψ hψ
  have hnorm : ‖minimalRelaxedSlope v hv‖ =
      ‖minimalRelaxedSlope (ψ.mulL2 (μ.restrict s) u)
        (cheegerEnergy_lipschitz_mul_ne_top u _ hu ψ hψ
          (BoundedContinuousFunction.coeFn_mulL2 ψ (μ.restrict s) u))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [minimalRelaxedSlope_norm_sq, minimalRelaxedSlope_norm_sq, he]
  exact hnorm.le.trans hlocal



end MeasureTheory
