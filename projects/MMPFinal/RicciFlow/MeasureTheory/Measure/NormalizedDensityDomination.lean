/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizedDensityLimit

/-!
# Domination of actual normalized profile measures

A positive lower bound for the actual profile integral produces a measure
domination bound. A positive limiting integral gives that bound eventually.
No probability or nonnegativity claim is made without the separate hypotheses
needed for those conclusions.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- A positive lower bound for the actual profile mass gives measure domination. -/
theorem withDensity_normalized_le_smul_of_mass_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {K m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (hF : ∀ᵐ x ∂μ, F x ≤ K) (hN : m ≤ ∫ x, F x ∂μ) :
    μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ))) ≤
      ENNReal.ofReal (K / m) • μ := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hF] with x hx
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_div_of_nonneg_right hx (hm.le.trans hN)).trans
    (div_le_div_of_nonneg_left hK hm hN)

/-- Positive limiting profile mass produces eventual domination of the normalized measure. -/
theorem eventually_withDensity_normalized_le_smul_of_mass_tendsto
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    (F : ∀ i, Ω i → ℝ) {K z : ℝ} (hK : 0 ≤ K) (hz : 0 < z)
    (hF : ∀ i, ∀ᵐ x ∂μ i, F i x ≤ K)
    (hN : Tendsto (fun i => ∫ x, F i x ∂μ i) l (nhds z)) :
    ∀ᶠ i in l, (μ i).withDensity
      (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂μ i))) ≤
        ENNReal.ofReal (2 * K / z) • μ i := by
  filter_upwards [hN.eventually_const_lt (show z / 2 < z by linarith)] with i hi
  have hb := withDensity_normalized_le_smul_of_mass_lower_bound
    hK (half_pos hz) (hF i) hi.le
  have heq : K / (z / 2) = 2 * K / z := by ring
  simpa only [heq] using hb
end MeasureTheory

