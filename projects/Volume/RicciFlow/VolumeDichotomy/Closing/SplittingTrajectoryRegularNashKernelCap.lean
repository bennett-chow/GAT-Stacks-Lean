/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Kernel caps from actual potential floors

The source-to-limit cap uses continuity of the exponential, avoiding any
logarithmic continuity assumption at zero density. The second result uses
the same density-weighted measure and full-support volume, not domination
by a distinguished law.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing

/-- A uniform source potential floor gives an actual limiting kernel cap,
including zero-density limit points and with no normalization-sign premise. -/
theorem kernel_cap_of_potential_floor_limit
    {K A : ℕ → ℝ} {k a C : ℝ}
    (hK : Tendsto K atTop (𝓝 k)) (hA : Tendsto A atTop (𝓝 a))
    (hfloor : ∀ᶠ i in atTop, -C ≤ -Real.log (K i) - A i) :
    k ≤ Real.exp (C - a) := by
  have he : Tendsto (fun i => Real.exp (C - A i)) atTop (𝓝 (Real.exp (C - a))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).sub hA)
  apply le_of_tendsto_of_tendsto hK he
  exact hfloor.mono fun i hi => Real.le_exp_of_log_le (by linarith)

/-- A continuous density bounded almost everywhere under its own weighted
law is bounded everywhere on a full-support volume space. -/
theorem continuous_density_cap_of_weighted_ae_cap
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] {K : X → ℝ} (hK : Continuous K)
    {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ᵐ x ∂μ.withDensity (fun y => ENNReal.ofReal (K y)), K x ≤ B) :
    ∀ x, K x ≤ B := by
  have hw := (ae_withDensity_iff (hK.measurable.ennreal_ofReal)).mp hcap
  have hc : ∀ᵐ x ∂μ, K x ≤ B := by
    filter_upwards [hw] with x hx
    by_cases hp : 0 < K x
    · exact hx ((ENNReal.ofReal_pos.mpr hp).ne')
    · exact (le_of_not_gt hp).trans hB
  have hz : μ {x | B < K x} = 0 := by
    simpa only [not_le] using ae_iff.mp hc
  intro x
  by_contra hx
  exact ((isOpen_lt continuous_const hK).measure_ne_zero μ
    ⟨x, lt_of_not_ge hx⟩) hz

/-- A potential floor under the actual density-weighted law gives a
pointwise cap. There is no domination by another pole's law. -/
theorem continuous_kernel_cap_of_density_weighted_floor
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [Measure.IsOpenPosMeasure μ] {K : X → ℝ} (hK : Continuous K)
    {C A : ℝ}
    (hfloor : ∀ᵐ x ∂μ.withDensity (fun y => ENNReal.ofReal (K y)),
      -C ≤ -Real.log (K x) - A) :
    ∀ x, K x ≤ Real.exp (C - A) := by
  apply continuous_density_cap_of_weighted_ae_cap μ hK (Real.exp_pos _).le
  exact hfloor.mono fun x hx => Real.le_exp_of_log_le (by linarith)


/-- The dimensional heat normalization cancels the actual spatial dilation
factor exactly, leaving one cap independent of the blowup scale. -/
theorem rescaled_normalized_potential_cap
    (n : ℕ) (C r σ : ℝ) (hr : 0 < r) (hσ : 0 < σ) :
    r ^ n * Real.exp (C - (n : ℝ) / 2 * Real.log (4 * Real.pi * (r ^ 2 * σ))) =
      Real.exp (C - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) := by
  have hlog : Real.log (4 * Real.pi * (r ^ 2 * σ)) =
      2 * Real.log r + Real.log (4 * Real.pi * σ) := by
    rw [show 4 * Real.pi * (r ^ 2 * σ) = r ^ 2 * (4 * Real.pi * σ) by ring,
      Real.log_mul (pow_ne_zero _ hr.ne') (by positivity), Real.log_pow]
    norm_num
  have he : Real.exp ((n : ℝ) * Real.log r) = r ^ n := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hr _)]
  have ha : C - (n : ℝ) / 2 * (2 * Real.log r + Real.log (4 * Real.pi * σ)) =
      (C - (n : ℝ) / 2 * Real.log (4 * Real.pi * σ)) - (n : ℝ) * Real.log r := by ring
  rw [hlog, ha, Real.exp_sub, he]
  field_simp [pow_ne_zero n hr.ne']

end RicciFlow.VolumeDichotomy.Closing
