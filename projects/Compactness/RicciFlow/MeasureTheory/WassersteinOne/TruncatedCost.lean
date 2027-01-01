/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-! # Gluing and test estimates for truncated transport -/

open scoped ENNReal NNReal
namespace MeasureTheory.ProbabilityMeasure

/-- Truncation at a common radius preserves the extended triangle inequality. -/
theorem min_edist_triangle {X : Type*} [PseudoEMetricSpace X]
    (x y z : X) (R : ℝ≥0∞) :
    min (edist x z) R ≤ min (edist x y) R + min (edist y z) R := by
  by_cases hxy : edist x y ≤ R
  · by_cases hyz : edist y z ≤ R
    · rw [min_eq_left hxy, min_eq_left hyz]
      exact (min_le_left _ _).trans (edist_triangle x y z)
    · rw [min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left bot_le)
  · rw [min_eq_right (le_of_not_ge hxy)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right bot_le)

/-- Gluing two couplings adds their truncated-distance cost bounds. -/
theorem exists_isCoupling_truncated_cost_le_add
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    (μ ν ξ : ProbabilityMeasure X) (R : ℝ≥0∞)
    {q12 q23 : Measure (X × X)}
    (h12 : q12.IsCoupling (μ : Measure X) (ν : Measure X))
    (h23 : q23.IsCoupling (ν : Measure X) (ξ : Measure X)) :
    ∃ q : Measure (X × X), q.IsCoupling (μ : Measure X) (ξ : Measure X) ∧
      (∫⁻ p, min (edist p.1 p.2) R ∂q) ≤
        (∫⁻ p, min (edist p.1 p.2) R ∂q12) +
        ∫⁻ p, min (edist p.1 p.2) R ∂q23 := by
  obtain ⟨Q, _hQ, hfst, hlast, houter⟩ :=
    Measure.exists_joint_of_isCoupling (μ : Measure X) (ν : Measure X) (ξ : Measure X) h12 h23
  refine ⟨Q.map (fun p => (p.1.1,p.2)),houter,?_⟩
  calc
    _ = ∫⁻ p, min (edist p.1.1 p.2) R ∂Q :=
      lintegral_map (by fun_prop) (by fun_prop)
    _ ≤ ∫⁻ p, min (edist p.1.1 p.1.2) R + min (edist p.1.2 p.2) R ∂Q :=
      lintegral_mono fun p => min_edist_triangle _ _ _ R
    _ = (∫⁻ p, min (edist p.1.1 p.1.2) R ∂Q) +
        ∫⁻ p, min (edist p.1.2 p.2) R ∂Q := lintegral_add_left (by fun_prop) _
    _ = _ := by
      congr 1
      · rw [← lintegral_map (by fun_prop : Measurable (fun p : X × X =>
          min (edist p.1 p.2) R)) measurable_fst, ← Measure.fst, hfst]
      · rw [← lintegral_map (by fun_prop : Measurable (fun p : X × X =>
          min (edist p.1 p.2) R))
          (by fun_prop : Measurable (fun p : (X × X) × X => (p.1.2, p.2))), hlast]

/-- Bounded Lipschitz tests with oscillation at most R are controlled by truncated coupling cost. -/
theorem edist_integral_le_truncated_cost_of_isCoupling
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (μ ν : ProbabilityMeasure X)
    {q : Measure (X × X)} (hq : q.IsCoupling (μ : Measure X) (ν : Measure X))
    (f : BoundedContinuousFunction X ℝ) (hf : LipschitzWith 1 f) (R : ℝ≥0)
    (hosc : ∀ x y, f x ≤ f y + R) :
    edist (∫ x, f x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X)) ≤
      ∫⁻ p, min (edist p.1 p.2) (R : ℝ≥0∞) ∂q := by
  let : IsProbabilityMeasure q := hq.isProbabilityMeasure
  have hfst : (∫ p, f p.1 ∂q) = ∫ x, f x ∂(μ : Measure X) := by
    rw [← hq.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have hsnd : (∫ p, f p.2 ∂q) = ∫ x, f x ∂(ν : Measure X) := by
    rw [← hq.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  rw [← hfst, ← hsnd]
  refine (edist_integral_le_lintegral_edist
    ((f.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable q)
    ((f.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable q)).trans ?_
  apply lintegral_mono
  intro p
  apply le_min
  · simpa using hf p.1 p.2
  · change edist (f p.1) (f p.2) ≤ (R : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [hosc p.1 p.2, hosc p.2 p.1]

end MeasureTheory.ProbabilityMeasure
