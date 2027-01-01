/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution

/-!
# Convex combinations of conjugate heat flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.15(a) (arXiv 2008.09298v2, `Prop_properties_CHK`(a)). Every finite convex
combination of conjugate heat flows is a conjugate heat flow: the weighted sum of the slice
probabilities is a probability measure and satisfies the original backward reproduction
identity. The weights are arbitrary nonnegative reals with sum one; zero weights are allowed.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- Kernel composition commutes with finite sums of measures. -/
private theorem comp_finsetSum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) (s : Finset ι) (μ : ι → Measure X) :
    κ ∘ₘ (∑ i ∈ s, μ i) = ∑ i ∈ s, κ ∘ₘ μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Measure.comp_add, ih]

/-- A finite convex combination of probability measures with weights summing to one. -/
private def convexProbability {X ι : Type*} [MeasurableSpace X] [Fintype ι] (w : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) (μ : ι → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ i, (w i : ℝ≥0∞) • (μ i : Measure X), ⟨by
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]⟩⟩

/-- Finite convex combinations of conjugate heat flows, journal Proposition 3.15(a). -/
def ConjugateHeatFlow.convexCombination (F : MetricFlow.{u} I) {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (μ : ι → F.ConjugateHeatFlow) :
    F.ConjugateHeatFlow where
  probability t := convexProbability w hw fun i => (μ i).probability t
  reproduction s t hst := by
    change ∑ i, (w i : ℝ≥0∞) • ((μ i).probability s : Measure (F.Slice s)) =
      F.kernel s t hst ∘ₘ ∑ i, (w i : ℝ≥0∞) • ((μ i).probability t : Measure (F.Slice t))
    rw [comp_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.comp_smul, (μ i).reproduction s t hst]

/-- The slice measures of a convex combination are the weighted sums of the slice measures. -/
@[simp] theorem ConjugateHeatFlow.convexCombination_probability (F : MetricFlow.{u} I)
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (μ : ι → F.ConjugateHeatFlow)
    (t : I) :
    ((ConjugateHeatFlow.convexCombination F w hw μ).probability t : Measure (F.Slice t)) =
      ∑ i, (w i : ℝ≥0∞) • ((μ i).probability t : Measure (F.Slice t)) := rfl

/-- A convex combination concentrated on one index is that conjugate heat flow. -/
theorem ConjugateHeatFlow.convexCombination_single (F : MetricFlow.{u} I) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) (μ : ι → F.ConjugateHeatFlow) :
    ConjugateHeatFlow.convexCombination F (Pi.single i 1) (by simp) μ = μ i := by
  apply ConjugateHeatFlow.ext F
  intro t
  apply ProbabilityMeasure.toMeasure_injective
  rw [convexCombination_probability, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Two-point convex combinations `a μ + (1 - a) ν`, for `a ≤ 1`. -/
def ConjugateHeatFlow.mix (F : MetricFlow.{u} I) (a : ℝ≥0) (ha : a ≤ 1)
    (μ ν : F.ConjugateHeatFlow) : F.ConjugateHeatFlow :=
  ConjugateHeatFlow.convexCombination F (![a, 1 - a]) (by simp [add_tsub_cancel_of_le ha])
    ![μ, ν]

/-- The slice measures of a two-point mixture. -/
@[simp] theorem ConjugateHeatFlow.mix_probability (F : MetricFlow.{u} I) (a : ℝ≥0) (ha : a ≤ 1)
    (μ ν : F.ConjugateHeatFlow) (t : I) :
    ((ConjugateHeatFlow.mix F a ha μ ν).probability t : Measure (F.Slice t)) =
      a • (μ.probability t : Measure (F.Slice t)) +
        (1 - a) • (ν.probability t : Measure (F.Slice t)) := by
  simp [ConjugateHeatFlow.mix, Fin.sum_univ_two]

end Bamler.MetricFlow

end
