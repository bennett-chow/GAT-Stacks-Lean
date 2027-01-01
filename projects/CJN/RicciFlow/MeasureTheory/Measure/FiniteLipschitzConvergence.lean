/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! A bounded Lipschitz convergence criterion for finite measures, including a
zero-mass limit. The proof derives probability convergence by normalization
and separately retains convergence of the actual finite masses. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace MeasureTheory.FiniteMeasure

private theorem integral_normalize_eq_inv_mass_mul
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    (μ : FiniteMeasure Y) (hμ : μ ≠ 0) (f : Y → ℝ) :
    (∫ y, f y ∂(μ.normalize : Measure Y)) =
      (μ.mass : ℝ)⁻¹ * ∫ y, f y ∂(μ : Measure Y) := by
  rw [toMeasure_normalize_eq_of_nonzero μ hμ]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, smul_eq_mul]

/-- For finite measures, mass convergence and convergence against bounded
Lipschitz tests suffice for weak convergence. The zero-mass limit is allowed. -/
theorem tendsto_of_mass_and_lipschitz_tests
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (μs : ℕ → FiniteMeasure Y) (μ : FiniteMeasure Y)
    (hmass : Tendsto (fun n => (μs n).mass) atTop (𝓝 μ.mass))
    (htest : ∀ ψ : Y →ᵇ ℝ, (∃ L, LipschitzWith L (ψ : Y → ℝ)) →
      Tendsto (fun n => ∫ y, ψ y ∂(μs n : Measure Y)) atTop
        (𝓝 (∫ y, ψ y ∂(μ : Measure Y)))) :
    Tendsto μs atTop (𝓝 μ) := by
  by_cases hμ : μ = 0
  · subst μ
    exact tendsto_zero_of_tendsto_zero_mass hmass
  have hnonzero : ∀ᶠ n in atTop, μs n ≠ 0 := by
    simp_rw [← mass_nonzero_iff]
    exact hmass (isOpen_compl_singleton.mem_nhds (μ.mass_nonzero_iff.mpr hμ))
  apply (tendsto_normalize_iff_tendsto hμ).mp
  refine ⟨?_, hmass⟩
  apply MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hfb hfl
  let ψ : Y →ᵇ ℝ := ⟨⟨f, hfl.choose_spec.continuous⟩, hfb⟩
  have hi : Tendsto (fun n => ((μs n).mass : ℝ)⁻¹) atTop (𝓝 (μ.mass : ℝ)⁻¹) :=
    ((NNReal.continuous_coe.tendsto μ.mass).comp hmass).inv₀
      (by exact_mod_cast μ.mass_nonzero_iff.mpr hμ)
  have ht := hi.mul (htest ψ hfl)
  rw [integral_normalize_eq_inv_mass_mul μ hμ]
  apply ht.congr'
  filter_upwards [hnonzero] with n hn
  exact (integral_normalize_eq_inv_mass_mul (μs n) hn f).symm

end MeasureTheory.FiniteMeasure
