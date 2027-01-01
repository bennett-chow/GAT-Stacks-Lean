/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NormalizedDensityLimit
import RicciFlow.MeasureTheory.Measure.WithDensityReference
import RicciFlow.MeasureTheory.Measure.WithDensityAbsoluteContinuity
import RicciFlow.MeasureTheory.Information.DensityReference

/-!
# Actual normalized probability density distances

The common-reference normalization estimate is identified with the actual
RN density distance between the normalized profile measures. Their absolute
continuity and probability normalization are produced. Uniformly bounded
common profiles therefore preserve this distance convergence without any
positive lower bound on the profile or all-index positive normalizers.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
/-- Actual normalized-profile density distance equals its common-reference formula. -/
theorem integral_abs_rnDeriv_normalized_reweight_sub_one_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {F : Ω → ℝ} (hFμ : Integrable F μ) (hFν : Integrable F ν)
    (hF0 : ∀ᵐ x ∂ν, 0 ≤ F x)
    (hN : 0 < ∫ x, F x ∂μ) (hZ : 0 < ∫ x, F x ∂ν) :
    let β := μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ)))
    let γ := ν.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂ν)))
    (∫ x, |(β.rnDeriv γ x).toReal - 1| ∂γ) =
      ∫ x, |F x * (μ.rnDeriv ν x).toReal / (∫ y, F y ∂μ) -
        F x / (∫ y, F y ∂ν)| ∂ν := by
  let β := μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ)))
  let γ := ν.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂ν)))
  let : IsProbabilityMeasure β :=
    isProbabilityMeasure_withDensity_normalized hFμ (hac.ae_le hF0) hN
  let : IsProbabilityMeasure γ :=
    isProbabilityMeasure_withDensity_normalized hFν hF0 hZ
  have hβγ : β ≪ γ := hac.withDensity_ofReal_div hFν.aestronglyMeasurable.aemeasurable hN hZ
  have hγν : γ ≪ ν := withDensity_absolutelyContinuous _ _
  change (∫ x, |(β.rnDeriv γ x).toReal - 1| ∂γ) = _
  rw [integral_abs_rnDeriv_sub_one_eq_common_reference hβγ hγν]
  have hβ : β = ν.withDensity (fun x => ENNReal.ofReal
      ((μ.rnDeriv ν x).toReal * (F x / (∫ y, F y ∂μ)))) :=
    withDensity_ofReal_eq_withDensity_rnDeriv_mul hac
      (hFν.aestronglyMeasurable.aemeasurable.div_const _)
  have hrβ : β.rnDeriv ν =ᵐ[ν] (fun x => ENNReal.ofReal
      ((μ.rnDeriv ν x).toReal * (F x / (∫ y, F y ∂μ)))) := by
    rw [hβ]
    exact Measure.rnDeriv_withDensity₀ ν
      (((μ.measurable_rnDeriv ν).ennreal_toReal.aemeasurable.mul
        (hFν.aestronglyMeasurable.aemeasurable.div_const _)).ennreal_ofReal)
  have hrγ := Measure.rnDeriv_withDensity₀ ν
    ((hFν.aestronglyMeasurable.aemeasurable.div_const (∫ y, F y ∂ν)).ennreal_ofReal)
  apply integral_congr_ae
  filter_upwards [hrβ, hrγ, hF0] with x hx hy hz
  change β.rnDeriv ν x = _ at hx
  change γ.rnDeriv ν x = _ at hy
  rw [hx, hy, ENNReal.toReal_ofReal
    (mul_nonneg ENNReal.toReal_nonneg (div_nonneg hz hN.le)),
    ENNReal.toReal_ofReal (div_nonneg hz hZ.le)]
  congr 1
  ring
end MeasureTheory

namespace MeasureTheory
/-- A bounded common profile controls the actual normalized probability density distance. -/
theorem integral_abs_rnDeriv_normalized_reweight_sub_one_le
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    {F : Ω → ℝ} (hF : AEStronglyMeasurable F ν)
    {K : ℝ} (hF0 : ∀ᵐ x ∂ν, 0 ≤ F x) (hFK : ∀ᵐ x ∂ν, F x ≤ K)
    (hN : 0 < ∫ x, F x ∂μ) (hZ : 0 < ∫ x, F x ∂ν) :
    let β := μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ)))
    let γ := ν.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂ν)))
    (∫ x, |(β.rnDeriv γ x).toReal - 1| ∂γ) ≤
      2 * K * (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) / (∫ y, F y ∂μ) := by
  have hb : ∀ᵐ x ∂ν, |F x| ≤ K := by
    filter_upwards [hF0, hFK] with x hx hk
    simpa only [abs_of_nonneg hx] using hk
  have hbμ : ∀ᵐ x ∂μ, |F x| ≤ K := hac.ae_le hb
  have hiν : Integrable F ν := (integrable_const K).mono' hF
    (by simpa only [Real.norm_eq_abs] using hb)
  have hiμ : Integrable F μ := (integrable_const K).mono'
    (AEStronglyMeasurable.mono_ac hac hF)
    (by simpa only [Real.norm_eq_abs] using hbμ)
  dsimp only
  rw [integral_abs_rnDeriv_normalized_reweight_sub_one_eq hac hiμ hiν hF0 hN hZ]
  exact integral_abs_normalized_reweight_sub_le hac hF hF0 hFK hN hZ
end MeasureTheory

namespace MeasureTheory
/-- Bounded common profiles preserve convergence of the actual normalized probability densities. -/
theorem tendsto_integral_abs_rnDeriv_normalized_reweight_sub_one
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (hac : ∀ i, μ i ≪ ν i) (F : ∀ i, Ω i → ℝ)
    (hF : ∀ i, AEStronglyMeasurable (F i) (ν i))
    {K z : ℝ} (hz : 0 < z)
    (hF0 : ∀ i, ∀ᵐ x ∂ν i, 0 ≤ F i x)
    (hFK : ∀ i, ∀ᵐ x ∂ν i, F i x ≤ K)
    (hZ : Tendsto (fun i => ∫ x, F i x ∂ν i) l (nhds z))
    (hL1 : Tendsto (fun i => ∫ x,
      |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) l (nhds 0)) :
    let β := fun i => (μ i).withDensity
      (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂μ i)))
    let γ := fun i => (ν i).withDensity
      (fun x => ENNReal.ofReal (F i x / (∫ y, F i y ∂ν i)))
    Tendsto (fun i => ∫ x, |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i) l (nhds 0) := by
  dsimp only
  obtain ⟨hN, hNp, hZp, _⟩ :=
    tendsto_normalized_reweight_of_density_difference μ ν hac F hF hz hF0 hFK hZ hL1
  have hu : Tendsto (fun i =>
      2 * K * (∫ x, |((μ i).rnDeriv (ν i) x).toReal - 1| ∂ν i) /
        (∫ x, F i x ∂μ i)) l (nhds 0) := by
    simpa only [Pi.div_def, mul_zero, zero_div] using
      (hL1.const_mul (2 * K)).div hN hz.ne'
  apply squeeze_zero' (Eventually.of_forall fun i => integral_nonneg fun x => abs_nonneg _) _ hu
  filter_upwards [hNp, hZp] with i hi hj
  exact integral_abs_rnDeriv_normalized_reweight_sub_one_le (hac i) (hF i)
    (hF0 i) (hFK i) hi hj
end MeasureTheory
