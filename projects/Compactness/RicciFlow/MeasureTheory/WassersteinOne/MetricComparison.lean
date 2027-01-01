/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Topology

/-!
# Extended dual Wasserstein distance under a change of metric

Both pseudometrics are explicit and use the same measurable space and actual
probability measures. Bounded test functions are transported with their actual
Lipschitz constants. No first-moment hypothesis is imposed. The upper comparison
and exact scaling retain scale zero, including the convention zero times infinity.
Together with Basic and Topology this closes ER-PROB-w1-extended.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [MeasurableSpace X]

/-- A pointwise upper metric bound gives the same upper bound for extended dual distances. -/
theorem wassersteinOne_le_of_dist_le (d₁ d₂ : PseudoMetricSpace X)
    (μ ν : ProbabilityMeasure X) {C : ℝ≥0}
    (hd : ∀ x y, d₂.dist x y ≤ C * d₁.dist x y) :
    @wassersteinOne X d₂ _ μ ν ≤ (C : ℝ≥0∞) * @wassersteinOne X d₁ _ μ ν := by
  let : PseudoMetricSpace X := d₂
  apply (wassersteinOne_le_iff μ ν _).2
  intro f hf
  let fFun : X → ℝ := f
  have hfDist (x y : X) : dist (fFun x) (fFun y) ≤ d₂.dist x y := by
    simpa using hf.dist_le_mul x y
  have hb : ∃ R, ∀ x y, dist (fFun x) (fFun y) ≤ R := f.bounded
  let : PseudoMetricSpace X := d₁
  have hg : LipschitzWith C fFun := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hfDist x y).trans (hd x y)
  let g : X →ᵇ ℝ := ⟨⟨fFun, hg.continuous⟩, hb⟩
  calc
    _ ≤ edist (∫ x, g x ∂(μ : Measure X)) (∫ x, g x ∂(ν : Measure X)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := edist_integral_le_lipschitz_mul_wassersteinOne μ ν g hg

/-- A positive lower metric bound gives the same lower bound for extended dual distances. -/
theorem mul_wassersteinOne_le_of_le_dist (d₁ d₂ : PseudoMetricSpace X)
    (μ ν : ProbabilityMeasure X) {c : ℝ≥0} (hc : 0 < c)
    (hd : ∀ x y, c * d₁.dist x y ≤ d₂.dist x y) :
    (c : ℝ≥0∞) * @wassersteinOne X d₁ _ μ ν ≤ @wassersteinOne X d₂ _ μ ν := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hdist (x y : X) : d₁.dist x y ≤ (c⁻¹ : ℝ≥0) * d₂.dist x y := by
    rw [NNReal.coe_inv]
    calc
      _ = (c : ℝ)⁻¹ * ((c : ℝ) * d₁.dist x y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd x y) (inv_nonneg.mpr c.coe_nonneg)
  have h := mul_le_mul_right (wassersteinOne_le_of_dist_le d₂ d₁ μ ν hdist) (c : ℝ≥0∞)
  have hcancel : (c : ℝ≥0∞) * (c⁻¹ : ℝ≥0) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hc.ne'
  simpa only [← mul_assoc, hcancel, one_mul] using h

/-- Two-sided metric comparison for the same actual probabilities, without moment assumptions. -/
theorem wassersteinOne_metric_comparison (d₁ d₂ : PseudoMetricSpace X)
    (μ ν : ProbabilityMeasure X) {c C : ℝ≥0} (hc : 0 < c)
    (hlower : ∀ x y, c * d₁.dist x y ≤ d₂.dist x y)
    (hupper : ∀ x y, d₂.dist x y ≤ C * d₁.dist x y) :
    (c : ℝ≥0∞) * @wassersteinOne X d₁ _ μ ν ≤ @wassersteinOne X d₂ _ μ ν ∧
    @wassersteinOne X d₂ _ μ ν ≤ (C : ℝ≥0∞) * @wassersteinOne X d₁ _ μ ν :=
  ⟨mul_wassersteinOne_le_of_le_dist d₁ d₂ μ ν hc hlower,
    wassersteinOne_le_of_dist_le d₁ d₂ μ ν hupper⟩

/-- Exact metric scaling, including the zero pseudometric and infinite dual distances. -/
theorem wassersteinOne_eq_mul_of_dist_eq (d₁ d₂ : PseudoMetricSpace X)
    (μ ν : ProbabilityMeasure X) (c : ℝ≥0)
    (hd : ∀ x y, d₂.dist x y = c * d₁.dist x y) :
    @wassersteinOne X d₂ _ μ ν = (c : ℝ≥0∞) * @wassersteinOne X d₁ _ μ ν := by
  apply le_antisymm (wassersteinOne_le_of_dist_le d₁ d₂ μ ν (fun x y => (hd x y).le))
  by_cases hc : c = 0
  · simp [hc]
  · exact mul_wassersteinOne_le_of_le_dist d₁ d₂ μ ν (pos_iff_ne_zero.mpr hc)
      (fun x y => (hd x y).ge)

end MeasureTheory.ProbabilityMeasure
