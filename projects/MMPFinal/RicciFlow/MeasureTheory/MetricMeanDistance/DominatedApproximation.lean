/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Subgaussian
import RicciFlow.MeasureTheory.MetricMeanDistance.SubgaussianMoments
import RicciFlow.MeasureTheory.MetricMeanDistance.DensityStability

/-!
# Concentration costs through a dominated approximation

The actual finite independent cost bound is transferred from a dominated
probability approximation to a density-close target with an anchored
second moment. Row concentration supplies the approximation's moment.
The varying-space version allows probability, domination, target moments
and absolute continuity only eventually, as needed by actual profile
normalizers that become positive in the source limit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory
/-- A dominated approximation transfers the concentration cost to a density-close target. -/
theorem metricMeanDistance_le_of_subgaussian_domination_density_difference
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β γ : Measure X} [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] [IsProbabilityMeasure γ] {o : X} {c C : ℝ≥0}
    (hrow : ∀ f : X → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂α) c α)
    (hdom : β ≤ (C : ℝ≥0∞) • α)
    (hγ : MemLp (fun x => dist o x) 2 γ) (hac : β ≪ γ) :
    metricMeanDistance γ α ≤ ENNReal.ofReal
      (2 * (∫ x, dist o x ∂α) + Real.sqrt (2 * (c : ℝ) * Real.log C) +
        Real.sqrt ((C : ℝ) * ((∫ x, dist o x ∂α) ^ 2 +
          4 * Real.exp ((c : ℝ) / 2)) + (∫ x, dist o x ^ 2 ∂γ)) *
          Real.sqrt (∫ x, |(β.rnDeriv γ x).toReal - 1| ∂γ)) := by
  obtain ⟨hα2, _⟩ :=
    (hrow (fun x => dist o x) (LipschitzWith.dist_right o)).memLp_and_integral_sq_le_of_centered
  have hα1 := hα2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  obtain ⟨hβ2, hMb⟩ := memLp_dist_and_integral_sq_le_of_subgaussian_and_domination
    (o := o) hrow hdom
  have hb := metricMeanDistance_le_of_subgaussian_and_domination hα1 hrow hdom
  have hbR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => dist_nonneg))
    (Real.sqrt_nonneg _))] at hbR
  have hd := abs_metricMeanDistance_toReal_sub_le_of_density_difference hα1 hβ2 hγ hac
  have hd' := hd.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (add_le_add hMb (le_refl _))) (Real.sqrt_nonneg _))
  have hγ1 := hγ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfin : metricMeanDistance γ α ≠ ∞ := by
    rw [metricMeanDistance_eq_ofReal_integral_integral_of_first_moments hα1 hγ1]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  have hl := (neg_le_abs ((metricMeanDistance β α).toReal -
    (metricMeanDistance γ α).toReal)).trans hd'
  linarith
end MeasureTheory

namespace MeasureTheory
/-- Eventual row and target hypotheses give the actual asymptotic concentration endpoint cost. -/
theorem eventually_metricMeanDistance_le_of_subgaussian_domination_density_difference
    {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] (α β γ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (α i)] (o : ∀ i, X i) {c C : ℝ≥0} {A M : ℝ}
    (hrow : ∀ i, ∀ f : X i → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂α i) c (α i))
    (hβp : ∀ᶠ i in l, IsProbabilityMeasure (β i))
    (hγp : ∀ᶠ i in l, IsProbabilityMeasure (γ i))
    (hdom : ∀ᶠ i in l, β i ≤ (C : ℝ≥0∞) • α i)
    (hγ : ∀ᶠ i in l, MemLp (fun x => dist (o i) x) 2 (γ i))
    (hac : ∀ᶠ i in l, β i ≪ γ i)
    (hA : ∀ᶠ i in l, (∫ x, dist (o i) x ∂α i) ≤ A)
    (hM : ∀ᶠ i in l, (∫ x, dist (o i) x ^ 2 ∂γ i) ≤ M)
    (hL1 : Tendsto (fun i => ∫ x,
      |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i) l (nhds 0)) :
    ∀ δ > 0, ∀ᶠ i in l, metricMeanDistance (γ i) (α i) ≤
      ENNReal.ofReal (2 * A + Real.sqrt (2 * (c : ℝ) * Real.log C) + δ) := by
  intro δ hδ
  have hr : Tendsto (fun i => Real.sqrt (∫ x,
      |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i)) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hL1
  have he : Tendsto (fun i =>
      Real.sqrt ((C : ℝ) * (A ^ 2 + 4 * Real.exp ((c : ℝ) / 2)) + M) *
        Real.sqrt (∫ x, |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i)) l (nhds 0) := by
    simpa using hr.const_mul
      (Real.sqrt ((C : ℝ) * (A ^ 2 + 4 * Real.exp ((c : ℝ) / 2)) + M))
  filter_upwards [hβp, hγp, hdom, hγ, hac, hA, hM, he.eventually_lt_const hδ]
    with i hβi hγi hdi hgi hai hAi hMi hei
  let : IsProbabilityMeasure (β i) := hβi
  let : IsProbabilityMeasure (γ i) := hγi
  have hb := metricMeanDistance_le_of_subgaussian_domination_density_difference
    (o := o i) (hrow i) hdi hgi hai
  apply hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : (∫ x, dist (o i) x ∂α i) ^ 2 ≤ A ^ 2 := by
    have h0 : 0 ≤ ∫ x, dist (o i) x ∂α i := integral_nonneg fun x => dist_nonneg
    nlinarith
  have hmoment := add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add hsq (le_refl (4 * Real.exp ((c : ℝ) / 2)))) C.coe_nonneg) hMi
  have herr := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmoment)
    (Real.sqrt_nonneg (∫ x, |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i))
  linarith
end MeasureTheory
