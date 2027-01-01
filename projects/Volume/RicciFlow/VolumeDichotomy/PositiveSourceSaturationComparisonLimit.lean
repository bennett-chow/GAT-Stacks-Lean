/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationFatou

/-! # First remove the spatial cutoff, then the bounded value saturation -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [MeasurableSpace X]

/-- At fixed `L`, Fatou removes the literal squared spatial cutoff and
the actual `O(L/R)` error. No monotonicity of the cutoff is required. -/
theorem positiveSourceSaturation_remove_spatial_cutoff
    (μ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ] (τ : Measure ℝ) [SFinite τ]
    (U Q : ℝ → X → ℝ) (ζ : ℝ → ℝ → X → ℝ) (s C D L : ℝ)
    (hU : Measurable (Function.uncurry U))
    (hQ : Measurable (Function.uncurry Q))
    (hζ : ∀ R, Measurable (Function.uncurry (ζ R)))
    (hζlim : ∀ t x, Tendsto (fun n : ℕ => ζ ((n : ℝ)+1) t x) atTop (𝓝 1))
    (hcompact : ∀ R : ℝ, 0 < R →
      (∫⁻ x, ENNReal.ofReal ((ζ R s x)^2 * positiveSourceSaturation L (U s x)) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((ζ R t x)^2 *
        (positiveSourceSaturationSlope L (U t x)*Q t x)) ∂κ t ∂τ) ≤
          ENNReal.ofReal C + ENNReal.ofReal (8*L*D*|s|/R)) :
    (∫⁻ x, ENNReal.ofReal (positiveSourceSaturation L (U s x)) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal
        (positiveSourceSaturationSlope L (U t x)*Q t x) ∂κ t ∂τ) ≤ ENNReal.ofReal C := by
  have hUs : Measurable (U s) := hU.comp (measurable_const.prodMk measurable_id)
  have hζs (R : ℝ) : Measurable (ζ R s) :=
    (hζ R).comp (measurable_const.prodMk measurable_id)
  have hs : Tendsto (fun n : ℕ => 8*L*D*|s|/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8*L*D*|s|)
  refine positiveSourceSaturation_kernel_two_term_fatou μ κ τ
    (F := fun n x => ENNReal.ofReal ((ζ ((n : ℝ)+1) s x)^2 *
      positiveSourceSaturation L (U s x)))
    (G := fun n t x => ENNReal.ofReal ((ζ ((n : ℝ)+1) t x)^2 *
      (positiveSourceSaturationSlope L (U t x)*Q t x)))
    (e := fun n => ENNReal.ofReal (8*L*D*|s|/((n : ℝ)+1)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact (((hζs _).pow_const 2).mul
      ((positiveSourceSaturation_contDiff L).continuous.measurable.comp hUs)).ennreal_ofReal
  · intro n
    exact (((hζ _).pow_const 2).mul
      (((positiveSourceSaturationSlope_continuous L).measurable.comp hU).mul hQ)).ennreal_ofReal
  · exact ((positiveSourceSaturation_contDiff L).continuous.measurable.comp hUs).ennreal_ofReal
  · exact (((positiveSourceSaturationSlope_continuous L).measurable.comp hU).mul hQ).ennreal_ofReal
  · intro x
    simpa only [one_pow, one_mul] using ENNReal.tendsto_ofReal
      (((hζlim s x).pow 2).mul_const (positiveSourceSaturation L (U s x)))
  · intro t x
    simpa only [one_pow, one_mul] using ENNReal.tendsto_ofReal
      (((hζlim t x).pow 2).mul_const (positiveSourceSaturationSlope L (U t x)*Q t x))
  · simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hs
  · intro n
    exact hcompact _ (by positivity)

/-- Two genuine Fatou passages retain both initial data and the full source
integral. Neither global integrability nor a Dirichlet approximation is assumed. -/
theorem positiveSourceSaturation_lintegral_bound_of_compact_comparison
    (μ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ] (τ : Measure ℝ) [SFinite τ]
    (U Q : ℝ → X → ℝ) (ζ : ℝ → ℝ → X → ℝ) (s C D : ℝ)
    (hU : Measurable (Function.uncurry U)) (hQ : Measurable (Function.uncurry Q))
    (hζ : ∀ R, Measurable (Function.uncurry (ζ R)))
    (hζlim : ∀ t x, Tendsto (fun n : ℕ => ζ ((n : ℝ)+1) t x) atTop (𝓝 1))
    (hcompact : ∀ R L : ℝ, 0 < R → 0 < L →
      (∫⁻ x, ENNReal.ofReal ((ζ R s x)^2 * positiveSourceSaturation L (U s x)) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((ζ R t x)^2 *
        (positiveSourceSaturationSlope L (U t x)*Q t x)) ∂κ t ∂τ) ≤
          ENNReal.ofReal C + ENNReal.ofReal (8*L*D*|s|/R)) :
    (∫⁻ x, ENNReal.ofReal (U s x) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal (Q t x) ∂κ t ∂τ) ≤ ENNReal.ofReal C := by
  have hUs : Measurable (U s) := hU.comp (measurable_const.prodMk measurable_id)
  refine positiveSourceSaturation_kernel_two_term_fatou μ κ τ
    (F := fun n x => ENNReal.ofReal (positiveSourceSaturation ((n : ℝ)+1) (U s x)))
    (G := fun n t x => ENNReal.ofReal
      (positiveSourceSaturationSlope ((n : ℝ)+1) (U t x)*Q t x)) (e := fun _ => 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    exact ((positiveSourceSaturation_contDiff _).continuous.measurable.comp hUs).ennreal_ofReal
  · intro n
    exact (((positiveSourceSaturationSlope_continuous _).measurable.comp hU).mul hQ).ennreal_ofReal
  · exact hUs.ennreal_ofReal
  · exact hQ.ennreal_ofReal
  · intro x
    exact ENNReal.tendsto_ofReal (tendsto_positiveSourceSaturation_input (U s x))
  · intro t x
    simpa only [one_mul] using ENNReal.tendsto_ofReal
      ((tendsto_positiveSourceSaturationSlope_one (U t x)).mul_const (Q t x))
  · exact tendsto_const_nhds
  · intro n
    simpa only [add_zero] using positiveSourceSaturation_remove_spatial_cutoff μ κ τ U Q ζ
      s C D ((n : ℝ)+1) hU hQ hζ hζlim
      (fun R hR => hcompact R _ hR (by positivity))

/-- Finite comparison after the two limits restores every ordinary integral
required by the existing positive-source consumer, including almost-everywhere
spatial integrability of the source. -/
theorem positiveSourceSaturation_integrable_of_compact_comparison
    (μ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ] (τ : Measure ℝ) [SFinite τ]
    (U Q : ℝ → X → ℝ) (ζ : ℝ → ℝ → X → ℝ) (s C D : ℝ)
    (hU : Measurable (Function.uncurry U)) (hQ : Measurable (Function.uncurry Q))
    (hU0 : ∀ x, 0 ≤ U s x) (hQ0 : ∀ t x, 0 ≤ Q t x) (hC : 0 ≤ C)
    (hζ : ∀ R, Measurable (Function.uncurry (ζ R)))
    (hζlim : ∀ t x, Tendsto (fun n : ℕ => ζ ((n : ℝ)+1) t x) atTop (𝓝 1))
    (hcompact : ∀ R L : ℝ, 0 < R → 0 < L →
      (∫⁻ x, ENNReal.ofReal ((ζ R s x)^2 * positiveSourceSaturation L (U s x)) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((ζ R t x)^2 *
        (positiveSourceSaturationSlope L (U t x)*Q t x)) ∂κ t ∂τ) ≤
          ENNReal.ofReal C + ENNReal.ofReal (8*L*D*|s|/R)) :
    Integrable (U s) μ ∧ (∀ᵐ t ∂τ, Integrable (Q t) (κ t)) ∧
      Integrable (fun t => ∫ x, Q t x ∂κ t) τ ∧
      (∫ x, U s x ∂μ) + (∫ t, ∫ x, Q t x ∂κ t ∂τ) ≤ C := by
  apply positiveSource_integrable_of_lintegral_bound μ κ τ (U s) Q
    (hU.comp (measurable_const.prodMk measurable_id)) hQ hU0 hQ0 C hC
  exact positiveSourceSaturation_lintegral_bound_of_compact_comparison μ κ τ U Q ζ s C D
    hU hQ hζ hζlim hcompact

end RicciFlow.VolumeDichotomy
