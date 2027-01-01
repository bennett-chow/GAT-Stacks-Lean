/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-! # Distance averages with a controlled first moment -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
namespace RicciFlow.Analysis.Integration

/-- Averaging distance against a nonnegative mass-one density changes it by
at most that density's first moment about the evaluation point. Integrability
of the distance average is constructed, not assumed. -/
theorem distance_average_integrable_and_close
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (p x : X) {k : X → ℝ}
    (hk : ∀ y, 0 ≤ k y) (hki : Integrable k μ) (hmass : ∫ y, k y ∂μ = 1)
    (hmoment : Integrable (fun y => k y * dist x y) μ) :
    Integrable (fun y => k y * dist p y) μ ∧
      |(∫ y, k y * dist p y ∂μ) - dist p x| ≤ ∫ y, k y * dist x y ∂μ := by
  have hmeas : AEStronglyMeasurable (fun y => k y * dist p y) μ := hki.aestronglyMeasurable.mul
    (continuous_const.dist continuous_id).aestronglyMeasurable
  have hbound : Integrable (fun y => k y * dist p x + k y * dist x y) μ :=
    (hki.mul_const _).add hmoment
  have hi : Integrable (fun y => k y * dist p y) μ := by
    apply hbound.mono' hmeas
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk y) dist_nonneg)]
    have h := mul_le_mul_of_nonneg_left (dist_triangle p x y) (hk y)
    nlinarith only [h]
  refine ⟨hi, ?_⟩
  have hconst : ∫ y, k y * dist p x ∂μ = dist p x := by
    rw [integral_mul_const, hmass, one_mul]
  have heq : (∫ y, k y * dist p y ∂μ) - dist p x =
      ∫ y, k y * dist p y - k y * dist p x ∂μ := by
    rw [integral_sub hi (hki.mul_const _), hconst]
  rw [heq]
  calc
    _ ≤ ∫ y, |k y * dist p y - k y * dist p x| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y => k y * dist p y - k y * dist p x)
    _ ≤ _ := by
      apply integral_mono (hi.sub (hki.mul_const _)).abs hmoment
      intro y
      change |k y * dist p y - k y * dist p x| ≤ k y * dist x y
      rw [← mul_sub, abs_mul, abs_of_nonneg (hk y)]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [dist_comm p y, dist_comm p x, dist_comm x y] using abs_dist_sub_le y x p) (hk y)

/-- Uniform additive distance control makes a continuous function proper. -/
theorem isProperMap_of_distance_le_add
    {X : Type*} [MetricSpace X] [ProperSpace X] (p : X) {f : X → ℝ} {C : ℝ}
    (hf : Continuous f) (hbound : ∀ x, dist p x ≤ f x + C) : IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, ?_⟩
  intro K hK
  obtain ⟨B, hB⟩ := hK.bddAbove
  refine (isCompact_closedBall p (B + C)).of_isClosed_subset
    (hK.isClosed.preimage hf) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_comm]
  have hb := hB hx
  linarith [hbound x]

/-- One mass-one kernel family with a uniform first moment gives a proper
distance average as soon as continuity of that actual average is established. -/
theorem isProperMap_distance_average
    {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (p : X) (k : X → X → ℝ) {C : ℝ}
    (hk : ∀ x y, 0 ≤ k x y) (hki : ∀ x, Integrable (k x) μ)
    (hmass : ∀ x, ∫ y, k x y ∂μ = 1)
    (hmoment : ∀ x, Integrable (fun y => k x y * dist x y) μ)
    (hbound : ∀ x, (∫ y, k x y * dist x y ∂μ) ≤ C)
    (hcont : Continuous (fun x => ∫ y, k x y * dist p y ∂μ)) :
    IsProperMap (fun x => ∫ y, k x y * dist p y ∂μ) := by
  apply isProperMap_of_distance_le_add p hcont (C := C)
  intro x
  have h := (distance_average_integrable_and_close μ p x (hk x) (hki x)
    (hmass x) (hmoment x)).2.trans (hbound x)
  have hl := (abs_le.mp h).1
  linarith

end RicciFlow.Analysis.Integration
