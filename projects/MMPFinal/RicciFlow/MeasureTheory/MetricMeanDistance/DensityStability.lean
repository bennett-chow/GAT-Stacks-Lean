/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.FirstMoment
import RicciFlow.MeasureTheory.Information.DensityTestDifference

/-!
# Actual independent distance costs under density convergence

Centering the finite mean-distance test at an anchor gives a function
bounded in absolute value by distance to the anchor. Anchored second
moments and the actual RN density difference therefore control the
independent cost difference. All mean distances in the comparison are
finite by the actual first-moment theorem, before using their real values.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory
/-- A centered mean-distance test has its L2 norm controlled by the anchored distance moment. -/
theorem memLp_centered_integral_dist_and_integral_sq_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] {o : X}
    (hα : Integrable (fun y => dist o y) α)
    (hβ : MemLp (fun x => dist o x) 2 β) :
    let F := fun x => (∫ y, dist x y ∂α) - ∫ y, dist o y ∂α
    MemLp F 2 β ∧ (∫ x, F x ^ 2 ∂β) ≤ ∫ x, dist o x ^ 2 ∂β := by
  let F := fun x => (∫ y, dist x y ∂α) - ∫ y, dist o y ∂α
  have hLip := lipschitzWith_integral_dist hα
  have hb (x : X) : |F x| ≤ dist o x := by
    simpa only [F, Real.dist_eq, NNReal.coe_one, one_mul, dist_comm x o] using
      hLip.dist_le_mul x o
  have hm : AEStronglyMeasurable F β :=
    (hLip.continuous.sub continuous_const).measurable.aestronglyMeasurable
  have hf : MemLp F 2 β := hβ.mono' hm
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  refine ⟨hf, integral_mono hf.integrable_sq hβ.integrable_sq (fun x => ?_)⟩
  nlinarith [hb x, sq_abs (F x), abs_nonneg (F x), dist_nonneg (x := o) (y := x)]
end MeasureTheory

namespace MeasureTheory
/-- Anchored second moments upgrade actual density closeness to independent distance stability. -/
theorem abs_metricMeanDistance_toReal_sub_le_of_density_difference
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β γ : Measure X} [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] [IsProbabilityMeasure γ] {o : X}
    (hα : Integrable (fun x => dist o x) α)
    (hβ : MemLp (fun x => dist o x) 2 β)
    (hγ : MemLp (fun x => dist o x) 2 γ) (hac : β ≪ γ) :
    |(metricMeanDistance β α).toReal - (metricMeanDistance γ α).toReal| ≤
      Real.sqrt ((∫ x, dist o x ^ 2 ∂β) + (∫ x, dist o x ^ 2 ∂γ)) *
        Real.sqrt (∫ x, |(β.rnDeriv γ x).toReal - 1| ∂γ) := by
  have hβ1 := hβ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hγ1 := hγ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [metricMeanDistance_eq_ofReal_integral_integral_of_first_moments hα hβ1,
    metricMeanDistance_eq_ofReal_integral_integral_of_first_moments hα hγ1,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => integral_nonneg fun _ => dist_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => integral_nonneg fun _ => dist_nonneg)]
  let F := fun x => (∫ y, dist x y ∂α) - ∫ y, dist o y ∂α
  obtain ⟨hFβ, hMb⟩ := memLp_centered_integral_dist_and_integral_sq_le hα hβ
  obtain ⟨hFγ, hMg⟩ := memLp_centered_integral_dist_and_integral_sq_le hα hγ
  have hb := abs_integral_sub_le_sqrt_moments_mul_sqrt_density_difference hac hFβ hFγ
  have hid : (∫ x, F x ∂β) - (∫ x, F x ∂γ) =
      (∫ x, ∫ y, dist x y ∂α ∂β) - (∫ x, ∫ y, dist x y ∂α ∂γ) := by
    dsimp only [F]
    rw [integral_sub (integrable_integral_dist_and_integral_le hα hβ1).1 (integrable_const _),
      integral_sub (integrable_integral_dist_and_integral_le hα hγ1).1 (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  change |(∫ x, F x ∂β) - (∫ x, F x ∂γ)| ≤ _ at hb
  rw [hid] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add hMb hMg))
    (Real.sqrt_nonneg _))
end MeasureTheory

namespace MeasureTheory
/-- Uniform anchored moments and density convergence give actual independent cost convergence. -/
theorem tendsto_metricMeanDistance_toReal_sub_of_density_difference
    {ι : Type*} {l : Filter ι} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] (α β γ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (β i)]
    [∀ i, IsProbabilityMeasure (γ i)] (o : ∀ i, X i)
    (hα : ∀ i, Integrable (fun x => dist (o i) x) (α i))
    (hβ : ∀ i, MemLp (fun x => dist (o i) x) 2 (β i))
    (hγ : ∀ i, MemLp (fun x => dist (o i) x) 2 (γ i))
    (hac : ∀ i, β i ≪ γ i) {C : ℝ}
    (hC : ∀ᶠ i in l, (∫ x, dist (o i) x ^ 2 ∂β i) +
      (∫ x, dist (o i) x ^ 2 ∂γ i) ≤ C)
    (hL1 : Tendsto (fun i => ∫ x,
      |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i) l (nhds 0)) :
    Tendsto (fun i => (metricMeanDistance (β i) (α i)).toReal -
      (metricMeanDistance (γ i) (α i)).toReal) l (nhds 0) := by
  have hroot : Tendsto (fun i => Real.sqrt (∫ x,
      |((β i).rnDeriv (γ i) x).toReal - 1| ∂γ i)) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hL1
  apply squeeze_zero_norm' _ (by simpa using hroot.const_mul (Real.sqrt C))
  filter_upwards [hC] with i hi
  rw [Real.norm_eq_abs]
  exact (abs_metricMeanDistance_toReal_sub_le_of_density_difference
    (hα i) (hβ i) (hγ i) (hac i)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))
end MeasureTheory
