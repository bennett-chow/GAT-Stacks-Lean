/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.MeanDistance
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic
/-! # Mean distance under changing-space transport
Journal Lemma 4.3 is proved first as extended one-sided inequalities, then as
the absolute difference of finite real iterated means.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory

/-- Changing-space transport bounds independent self-means, with infinite values allowed. -/
theorem metricMeanDistance_self_le_add_two_mul_gromovWassersteinOne
    {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    metricMeanDistance (μ : Measure X) μ ≤ metricMeanDistance (ν : Measure Y) ν +
      2 * gromovWassersteinOne μ ν := by
  simp only [gromovWassersteinOne, ENNReal.mul_iInf_of_ne (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ENNReal.add_iInf]
  apply le_iInf
  intro e
  have h := metricMeanDistance_self_le_add_two_mul_wassersteinOnePrimal
    (μ.map e.left) (ν.map e.right)
  change metricMeanDistance ((μ : Measure X).map e.left) ((μ : Measure X).map e.left) ≤
    metricMeanDistance ((ν : Measure Y).map e.right) ((ν : Measure Y).map e.right) +
      2 * e.cost μ ν at h
  rwa [metricMeanDistance_map_isometry _ _ e.isometry_left,
    metricMeanDistance_map_isometry _ _ e.isometry_right] at h
/-- Finite self-means satisfy the absolute-difference bound in journal Lemma 4.3. -/
theorem abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne
    {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hμ : metricMeanDistance (μ : Measure X) μ ≠ ∞)
    (hν : metricMeanDistance (ν : Measure Y) ν ≠ ∞) :
    ENNReal.ofReal |(metricMeanDistance (μ : Measure X) μ).toReal -
      (metricMeanDistance (ν : Measure Y) ν).toReal| ≤ 2 * gromovWassersteinOne μ ν := by
  by_cases htop : gromovWassersteinOne μ ν = ∞
  · simp [htop]
  have hcost : 2 * gromovWassersteinOne μ ν ≠ ∞ := by finiteness
  apply (ENNReal.ofReal_le_iff_le_toReal hcost).mpr
  apply abs_sub_le_iff.mpr
  have h1 := metricMeanDistance_self_le_add_two_mul_gromovWassersteinOne μ ν
  have h2 := metricMeanDistance_self_le_add_two_mul_gromovWassersteinOne ν μ
  rw [gromovWassersteinOne_comm ν μ] at h2
  have h1r := (ENNReal.toReal_le_toReal hμ (ENNReal.add_ne_top.mpr ⟨hν, hcost⟩)).mpr h1
  have h2r := (ENNReal.toReal_le_toReal hν (ENNReal.add_ne_top.mpr ⟨hμ, hcost⟩)).mpr h2
  rw [ENNReal.toReal_add hν hcost] at h1r
  rw [ENNReal.toReal_add hμ hcost] at h2r
  constructor <;> linarith
/-- The source's iterated real-integral formula, with finiteness explicitly justified. -/
theorem abs_integral_integral_dist_sub_le_gromovWassersteinOne
    {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hμ : metricMeanDistance (μ : Measure X) μ ≠ ∞)
    (hν : metricMeanDistance (ν : Measure Y) ν ≠ ∞) :
    ENNReal.ofReal |(∫ x, ∫ x', dist x x' ∂(μ : Measure X) ∂(μ : Measure X)) -
      (∫ y, ∫ y', dist y y' ∂(ν : Measure Y) ∂(ν : Measure Y))| ≤
        2 * gromovWassersteinOne μ ν := by
  rw [← metricMeanDistance_toReal_eq_integral_integral _ _ hμ,
    ← metricMeanDistance_toReal_eq_integral_integral _ _ hν]
  exact abs_sub_metricMeanDistance_toReal_le_gromovWassersteinOne μ ν hμ hν
/-- Finite changing-space transport preserves finite independent first moments. -/
theorem metricMeanDistance_ne_top_of_gromovWassersteinOne_ne_top
    {X Y : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (hν : metricMeanDistance (ν : Measure Y) ν ≠ ∞)
    (hW : gromovWassersteinOne μ ν ≠ ∞) :
    metricMeanDistance (μ : Measure X) μ ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness)
    (metricMeanDistance_self_le_add_two_mul_gromovWassersteinOne μ ν)

end MeasureTheory
