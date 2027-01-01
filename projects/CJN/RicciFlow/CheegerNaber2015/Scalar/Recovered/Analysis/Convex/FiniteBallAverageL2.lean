/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.ConditionalMeanSquare
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Convex.FiniteApproximation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.FiniteOverlap

/-! L2 bounds for the actual distance-tent averaging operator. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal ProbabilityTheory
namespace Metric

open Classical in
/-- A finite distance-tent average of actual ball means has squared L2 mass
at most the overlap multiplicity times the original squared L2 mass. -/
theorem setLIntegral_centerMass_ball_average_sq_le_overlap
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (s : Finset ι) (c : ι → X) {r : ℝ} (hr : 0 < r) {K U : Set X}
    (hK : MeasurableSet K) (hcover : ∀ x ∈ K, ∃ i ∈ s, dist x (c i) ≤ r)
    (hsub : ∀ i ∈ s, ball (c i) (2 * r) ⊆ U)
    (hpos : ∀ i ∈ s, μ (ball (c i) (2 * r)) ≠ 0)
    (hfin : ∀ i ∈ s, μ (ball (c i) (2 * r)) ≠ ⊤)
    {f : X → ℝ} (hf : Measurable f)
    (hfi : ∀ i ∈ s, IntegrableOn f (ball (c i) (2 * r)) μ)
    (hf2i : ∀ i ∈ s, IntegrableOn (fun x => f x ^ 2) (ball (c i) (2 * r)) μ)
    {N : ℝ≥0∞} (hover : ∀ x, ((s.filter (fun i => x ∈ ball (c i) (2 * r))).card : ℝ≥0∞) ≤ N) :
    (∫⁻ x in K, ‖s.centerMass (fun i => max 0 (2 * r - dist x (c i)))
      (fun i => ∫ y, f y ∂μ[|ball (c i) (2 * r)])‖ₑ ^ 2 ∂μ) ≤
      N * ∫⁻ x in U, ‖f x‖ₑ ^ 2 ∂μ := by
  classical
  let v := fun i => ∫ y, f y ∂μ[|ball (c i) (2 * r)]
  have hh := setLIntegral_enorm_sub_centerMass_distance_tent_sq_le μ s c hr hK hcover
    (f := fun _ => (0 : ℝ)) measurable_const v
  simp only [zero_sub, enorm_neg] at hh
  have heq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hlocal (i : ι) (hi : i ∈ s) :
      (∫⁻ _x in ball (c i) (2 * r), ‖v i‖ₑ ^ 2 ∂μ) ≤
        ∫⁻ x in ball (c i) (2 * r), ‖f x‖ₑ ^ 2 ∂μ := by
    simp only [heq]
    exact setLIntegral_sq_cond_average_le (hpos i hi) (hfin i hi) (hfi i hi) (hf2i i hi)
  exact hh.trans ((Finset.sum_le_sum hlocal).trans
    (sum_setLIntegral_le_of_bounded_overlap_subset μ s (fun i => ball (c i) (2 * r))
      (fun _ _ => isOpen_ball.measurableSet) hsub (hf.enorm.pow_const 2) hover))
end Metric
