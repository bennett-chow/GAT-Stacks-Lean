/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizedDensity
import RicciFlow.MeasureTheory.Information.DensityTestDifference

/-!
# Bounded common profile limits with actual normalizers

A common bounded nonnegative profile transfers its positive limiting
mass to an absolutely continuous family. Both actual masses are eventually
positive, and the normalized common-reference density difference tends
to zero. All limits allow varying source spaces and arbitrary filters.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- A bounded common profile preserves density convergence and produces its positive normalizers. -/
theorem tendsto_normalized_reweight_of_density_difference
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hac : ∀ i, μ i ≪ ν i) (F : ∀ i, Ω i → ℝ)
    (hF : ∀ i, AEStronglyMeasurable (F i) (ν i))
    {K z : ℝ} (hz : 0 < z)
    (hF0 : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ F i x)
    (hFK : ∀ i, ∀ᵐ x ∂ν i, F i x ≤ K)
    (hZ : Tendsto (fun i => ∫ x, F i x ∂ν i) l (𝓝 z))
    (hL1 : Tendsto (fun i => ∫ x,
      |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x ∂μ i) l (𝓝 z) ∧
    (∀ᶠ i in l, 0 < ∫ x, F i x ∂μ i) ∧
    (∀ᶠ i in l, 0 < ∫ x, F i x ∂ν i) ∧
    Tendsto (fun i => ∫ x,
      |F i x * ((μ i).rnDeriv (ν i) x).toReal / (∫ y, F i y ∂μ i) -
        F i x / (∫ y, F i y ∂ν i)| ∂ν i) l (𝓝 0) := by
  have hdiff : Tendsto (fun i => (∫ x, F i x ∂μ i) - ∫ x, F i x ∂ν i) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using hL1.const_mul K)
    exact Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs]
      apply abs_integral_sub_le_mul_density_difference_of_bounded (hac i) (hF i)
      filter_upwards [hF0 i, hFK i] with x hx hk
      simpa only [abs_of_nonneg hx] using hk
  have hN : Tendsto (fun i => ∫ x, F i x ∂μ i) l (𝓝 z) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hZ
  have hNp := hN.eventually_const_lt hz
  have hZp := hZ.eventually_const_lt hz
  refine ⟨hN, hNp, hZp, ?_⟩
  have hu : Tendsto (fun i =>
      2 * K * (∫ x, |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) /
        (∫ x, F i x ∂μ i)) l (𝓝 0) := by
    simpa only [Pi.div_def, mul_zero, zero_div] using (hL1.const_mul (2 * K)).div hN hz.ne'
  apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun x => abs_nonneg _) _ hu
  filter_upwards [hNp, hZp] with i hi hj
  exact integral_abs_normalized_reweight_sub_le (hac i) (hF i) (hF0 i) (hFK i) hi hj
end MeasureTheory

