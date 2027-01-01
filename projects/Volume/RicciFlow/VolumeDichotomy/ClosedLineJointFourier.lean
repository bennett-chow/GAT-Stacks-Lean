/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineFourierIdentification

/-! # Joint horizontal and line probabilities from mixed Fourier tests -/
noncomputable section
open MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private def weightedLineMarginal (μ : Measure (X × ℝ)) (f : X →ᵇ ℝ) : Measure ℝ :=
  (μ.withDensity (fun p => ENNReal.ofReal (f p.1))).map Prod.snd

private instance (μ : Measure (X × ℝ)) [IsFiniteMeasure μ] (f : X →ᵇ ℝ) :
    IsFiniteMeasure (weightedLineMarginal μ f) := by
  have hi : Integrable (fun p : X × ℝ => f p.1) μ :=
    Integrable.of_bound (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      ‖f‖ (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm p.1)
  let : IsFiniteMeasure (μ.withDensity (fun p => ENNReal.ofReal (f p.1))) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  unfold weightedLineMarginal
  infer_instance

private theorem integral_weightedLineMarginal (μ : Measure (X × ℝ)) (f : X →ᵇ ℝ)
    (hf : ∀ x, 0 ≤ f x) (b : ℝ → ℝ) (hb : Measurable b) :
    (∫ z, b z ∂weightedLineMarginal μ f) = ∫ p, f p.1 * b p.2 ∂μ := by
  unfold weightedLineMarginal
  have hw : Measurable (fun p : X × ℝ => ENNReal.ofReal (f p.1)) :=
    (f.continuous.measurable.comp measurable_fst).ennreal_ofReal
  rw [integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (μ := μ) hw
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun p => b p.2)]
  simp only [ENNReal.toReal_ofReal (hf _), smul_eq_mul]

/-- Testing a horizontal bounded continuous function against all translated
line cosines determines the joint law, without assuming independence of its
two marginals. -/
theorem closedLine_joint_measure_eq_of_mixed_cosines
    {μ ν : Measure (X × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (a : X →ᵇ ℝ) (k θ : ℝ),
      (∫ p, a p.1 * Real.cos (k * p.2 - θ) ∂μ) = ∫ p, a p.1 * Real.cos (k * p.2 - θ) ∂ν) :
    μ = ν := by
  have hm (a : X →ᵇ ℝ) (ha : ∀ x, 0 ≤ a x) :
      weightedLineMarginal μ a = weightedLineMarginal ν a := by
    apply closedLine_measure_eq_of_cos_tests
    intro k θ
    have hmeas : Measurable (fun z : ℝ => Real.cos (k*z-θ)) := by fun_prop
    simpa only [integral_weightedLineMarginal _ a ha _ hmeas] using h a k θ
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro a b
  have hpos (c : X →ᵇ ℝ) (hc : ∀ x, 0 ≤ c x) :
      (∫ p, c p.1 * b p.2 ∂μ) = ∫ p, c p.1 * b p.2 ∂ν := by
    rw [← integral_weightedLineMarginal μ c hc _ b.continuous.measurable,
      ← integral_weightedLineMarginal ν c hc _ b.continuous.measurable, hm c hc]
  have hint (ξ : Measure (X × ℝ)) [IsFiniteMeasure ξ] (c : X →ᵇ ℝ) :
      Integrable (fun p : X × ℝ => c p.1 * b p.2) ξ := by
    apply Integrable.of_bound ((c.continuous.measurable.comp measurable_fst).mul
      (b.continuous.measurable.comp measurable_snd)).aestronglyMeasurable (‖c‖ * ‖b‖)
    exact Filter.Eventually.of_forall fun p => (norm_mul _ _).le.trans
      (mul_le_mul (c.norm_coe_le_norm p.1) (b.norm_coe_le_norm p.2) (norm_nonneg _) (norm_nonneg _))
  have heq : (fun p : X × ℝ => a p.1 * b p.2) = fun p =>
      a⁺ p.1 * b p.2 - a⁻ p.1 * b p.2 := by
    funext p
    rw [← sub_mul]
    exact congrArg (fun q : ℝ => q * b p.2) (congrFun (congrArg DFunLike.coe
      (posPart_sub_negPart a)) p.1).symm
  rw [heq, integral_sub (hint μ _) (hint μ _), integral_sub (hint ν _) (hint ν _),
    hpos a⁺ (fun x => le_max_right _ _), hpos a⁻ (fun x => le_max_right _ _)]

end RicciFlow.VolumeDichotomy
