/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz
import CheegerColdingNaber.MeasureTheory.MeasurableAnchorBound
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-measure squared pointwise-slope approximation by actual local anchors. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
variable {X : Type*} [MetricSpace X]

/-- The finite real-valued upper slope of a Lipschitz real function is Borel. -/
theorem LipschitzWith.measurable_pointwiseLipschitz_toReal
    [MeasurableSpace X] [BorelSpace X] {F : X → ℝ} {A : ℝ≥0}
    (hF : LipschitzWith A F) : Measurable (fun x => (pointwiseLipschitz F x).toReal) := by
  apply measurable_of_Iio
  intro a
  let Q := {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) < a}
  have heq : {x : X | (pointwiseLipschitz F x).toReal < a} =
      ⋃ q : Q, {x : X | ∃ r : ℝ, 0 < r ∧
        ∀ y, dist x y < r → |F x - F y| ≤ (q.val : ℝ) * dist x y} := by
    ext x
    constructor
    · intro hx
      change (pointwiseLipschitz F x).toReal < a at hx
      obtain ⟨q, hq, hqa⟩ := exists_rat_btwn hx
      have hq0 : 0 ≤ (q : ℝ) := ENNReal.toReal_nonneg.trans hq.le
      apply mem_iUnion.mpr
      refine ⟨⟨q, hq0, hqa⟩, ?_⟩
      simpa only [mem_ofPred_eq, Real.dist_eq] using
        hF.exists_local_bound_of_pointwise_lt x hq
    · intro hx
      obtain ⟨q, r, hr, hlocal⟩ := mem_iUnion.mp hx
      have hbound := pointwiseLipschitz_le_of_local_bound F x q.property.1 hr
        (by simpa only [Real.dist_eq] using hlocal)
      have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      rw [ENNReal.toReal_ofReal q.property.1] at ht
      exact ht.trans_lt q.property.2
  change MeasurableSet {x : X | (pointwiseLipschitz F x).toReal < a}
  rw [heq]
  exact MeasurableSet.iUnion fun q : Q =>
    measurableSet_exists_local_anchor_bound hF.continuous (q.val : ℝ)

namespace LipschitzWith
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : X → ℝ} {A : ℝ≥0}

/-- Positive perturbations of the actual upper slope are measurable local
anchor coefficients, and their squared integrals have an explicit vanishing error. -/
theorem pointwiseLipschitz_perturbed_energy (hF : LipschitzWith A F)
    (μ : Measure X) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun x => (pointwiseLipschitz F x).toReal + δ) ∧
    (∀ x, 0 ≤ (pointwiseLipschitz F x).toReal + δ) ∧
    (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ y, dist x y < r →
      |F x - F y| ≤ ((pointwiseLipschitz F x).toReal + δ) * dist x y) ∧
    Integrable (fun x => (pointwiseLipschitz F x).toReal ^ 2) μ ∧
    Integrable (fun x => ((pointwiseLipschitz F x).toReal + δ) ^ 2) μ ∧
    (∫ x, ((pointwiseLipschitz F x).toReal + δ) ^ 2 ∂μ) ≤
      (∫ x, (pointwiseLipschitz F x).toReal ^ 2 ∂μ) +
        (2 * A * δ + δ ^ 2) * μ.real univ := by
  let L := fun x => (pointwiseLipschitz F x).toReal
  have hLm : Measurable L := hF.measurable_pointwiseLipschitz_toReal
  have hL0 (x : X) : 0 ≤ L x := ENNReal.toReal_nonneg
  have hLA (x : X) : L x ≤ A := hF.pointwiseLipschitz_toReal_le x
  have hL2 : Integrable (fun x => L x ^ 2) μ := by
    apply (integrable_const ((A : ℝ) ^ 2)).mono' (hLm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L x))]
    nlinarith [hL0 x, hLA x, A.coe_nonneg]
  have hK2 : Integrable (fun x => (L x + δ) ^ 2) μ := by
    apply (integrable_const (((A : ℝ) + δ) ^ 2)).mono'
      ((hLm.add_const δ).pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (L x + δ))]
    nlinarith [hL0 x, hLA x, A.coe_nonneg]
  refine ⟨hLm.add_const δ, fun x => add_nonneg (hL0 x) hδ.le, ?_, hL2, hK2, ?_⟩
  · intro x
    simpa only [Real.dist_eq] using hF.exists_local_bound_of_pointwise_lt x
      (lt_add_of_pos_right _ hδ)
  · have hbound (x : X) : (L x + δ) ^ 2 ≤ L x ^ 2 + (2 * A * δ + δ ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hLA x)) hδ.le]
    have h := integral_mono hK2 (hL2.add (integrable_const (2 * A * δ + δ ^ 2))) hbound
    simp only [Pi.add_apply] at h
    rw [integral_add hL2 (integrable_const (2 * A * δ + δ ^ 2)), integral_const] at h
    simpa only [L, smul_eq_mul, mul_comm (μ.real univ)] using h
end LipschitzWith
