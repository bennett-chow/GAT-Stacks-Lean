/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic

/-!
# First moments and the actual mean-distance test

A first distance moment gives every fixed-source distance domain.
Against a probability row, mean distance is 1-Lipschitz. Two anchored
first moments give actual outer integrability and identify the canonical
extended independent mean with its finite real iterated integral.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
/-- A finite first distance moment at one anchor gives it at every anchor. -/
theorem integrable_dist_of_integrable_dist
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {o : X}
    (ho : Integrable (fun y => dist o y) μ) (x : X) :
    Integrable (fun y => dist x y) μ := by
  apply ((integrable_const (dist x o)).add ho).mono'
    (continuous_const.dist continuous_id).measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply] using
      dist_triangle x o y
/-- The mean distance to a probability row is a genuine 1-Lipschitz test. -/
theorem lipschitzWith_integral_dist
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {o : X}
    (ho : Integrable (fun y => dist o y) μ) :
    LipschitzWith 1 (fun x => ∫ y, dist x y ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rw [← integral_sub (integrable_dist_of_integrable_dist ho x)
    (integrable_dist_of_integrable_dist ho z)]
  calc
    _ ≤ ∫ y, |dist x y - dist z y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, dist x z ∂μ := by
      apply integral_mono_ae ((integrable_dist_of_integrable_dist ho x).sub
        (integrable_dist_of_integrable_dist ho z)).abs (integrable_const _)
      exact Filter.Eventually.of_forall fun y => by
        simpa only [Pi.sub_apply, Real.dist_eq, dist_self, add_zero] using
          dist_dist_dist_le x y z y
    _ = _ := by simp
end MeasureTheory

namespace MeasureTheory
/-- First moments give an integrable mean-distance test and its explicit integral bound. -/
theorem integrable_integral_dist_and_integral_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsFiniteMeasure β] {o : X}
    (hα : Integrable (fun y => dist o y) α)
    (hβ : Integrable (fun y => dist o y) β) :
    Integrable (fun x => ∫ y, dist x y ∂α) β ∧
      (∫ x, ∫ y, dist x y ∂α ∂β) ≤
        (∫ x, dist o x ∂β) + β.real Set.univ * (∫ y, dist o y ∂α) := by
  let F := fun x => ∫ y, dist x y ∂α
  let A := ∫ y, dist o y ∂α
  have hF0 (x : X) : 0 ≤ F x := integral_nonneg fun y => dist_nonneg
  have hbound (x : X) : F x ≤ dist o x + A := by
    calc
      _ ≤ ∫ y, dist x o + dist o y ∂α :=
        integral_mono (integrable_dist_of_integrable_dist hα x)
          ((integrable_const _).add hα) (fun y => dist_triangle x o y)
      _ = _ := by rw [integral_add (integrable_const _) hα]; simp [A, dist_comm]
  have hi : Integrable F β := (hβ.add (integrable_const A)).mono'
    (lipschitzWith_integral_dist hα).continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 x), Pi.add_apply] using hbound x)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x, dist o x + A ∂β := integral_mono hi (hβ.add (integrable_const A)) hbound
    _ = _ := by
      rw [integral_add hβ (integrable_const A)]
      simp only [integral_const, smul_eq_mul, A]
end MeasureTheory

namespace MeasureTheory
/-- Actual first moments identify the extended mean distance with its finite real integral. -/
theorem metricMeanDistance_eq_ofReal_integral_integral_of_first_moments
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α β : Measure X} [IsProbabilityMeasure α] [IsFiniteMeasure β] {o : X}
    (hα : Integrable (fun y => dist o y) α)
    (hβ : Integrable (fun y => dist o y) β) :
    metricMeanDistance β α = ENNReal.ofReal (∫ x, ∫ y, dist x y ∂α ∂β) := by
  have hinner (x : X) : (∫⁻ y, edist x y ∂α) =
      ENNReal.ofReal (∫ y, dist x y ∂α) := by
    simp_rw [edist_dist]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_dist_of_integrable_dist hα x)
      (Filter.Eventually.of_forall fun y => dist_nonneg)).symm
  unfold metricMeanDistance
  simp_rw [hinner]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_integral_dist_and_integral_le hα hβ).1
    (Filter.Eventually.of_forall fun x => integral_nonneg fun y => dist_nonneg)).symm
end MeasureTheory

