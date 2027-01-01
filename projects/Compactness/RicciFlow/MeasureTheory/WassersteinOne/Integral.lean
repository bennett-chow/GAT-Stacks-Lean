/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Lipschitz

/-!
# Unbounded nonnegative Lipschitz tests

Monotone truncation extends the dual Wasserstein estimate to nonnegative
Lipschitz functions without imposing integrability or moment assumptions.
-/

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private noncomputable def nonnegativeTruncation
    (f : X → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (k : ℝ≥0) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x) (k : ℝ), hf.min continuous_const⟩ k (by
      intro x y
      change dist (min (f x) (k : ℝ)) (min (f y) (k : ℝ)) ≤ k
      rw [Real.dist_eq, abs_sub_le_iff]
      have hx0 : 0 ≤ min (f x) (k : ℝ) := le_min (h0 x) k.coe_nonneg
      have hy0 : 0 ≤ min (f y) (k : ℝ) := le_min (h0 y) k.coe_nonneg
      have hxk : min (f x) (k : ℝ) ≤ k := min_le_right _ _
      have hyk : min (f y) (k : ℝ) ≤ k := min_le_right _ _
      constructor <;> linarith)

/-- A nonnegative Lipschitz function satisfies the dual transport integral bound,
even when its integrals are infinite. Bounded truncations justify the extension
from the bounded tests used to define `wassersteinOne`. -/
theorem lintegral_ofReal_le_lipschitz_mul_wassersteinOne_add
    (μ ν : ProbabilityMeasure X) {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (h0 : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure X)) ≤
      (L : ℝ≥0∞) * wassersteinOne μ ν +
        ∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X) := by
  have htrunc (k : ℝ≥0) :
      (∫⁻ x, min (ENNReal.ofReal (f x)) (k : ℝ≥0∞) ∂(μ : Measure X)) ≤
        (L : ℝ≥0∞) * wassersteinOne μ ν +
          ∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X) := by
    let g := nonnegativeTruncation f hf.continuous h0 k
    have hg : LipschitzWith L g := hf.min_const k
    have hg0 : ∀ x, 0 ≤ g x := fun x => le_min (h0 x) k.coe_nonneg
    have htest := edist_integral_le_lipschitz_mul_wassersteinOne μ ν g hg
    have hdiff : ENNReal.ofReal ((∫ x, g x ∂(μ : Measure X)) -
        ∫ x, g x ∂(ν : Measure X)) ≤ (L : ℝ≥0∞) * wassersteinOne μ ν :=
      (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans (by
        simpa only [edist_dist, Real.dist_eq] using htest)
    have hbound : ENNReal.ofReal (∫ x, g x ∂(μ : Measure X)) ≤
        (L : ℝ≥0∞) * wassersteinOne μ ν +
          ∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure X) := by
      calc
        _ = ENNReal.ofReal (((∫ x, g x ∂(μ : Measure X)) -
              ∫ x, g x ∂(ν : Measure X)) + ∫ x, g x ∂(ν : Measure X)) := by
          rw [sub_add_cancel]
        _ ≤ ENNReal.ofReal ((∫ x, g x ∂(μ : Measure X)) -
              ∫ x, g x ∂(ν : Measure X)) +
            ENNReal.ofReal (∫ x, g x ∂(ν : Measure X)) := ENNReal.ofReal_add_le
        _ ≤ _ := add_le_add hdiff (by
          rw [ofReal_integral_eq_lintegral_ofReal (g.integrable _)
            (Filter.Eventually.of_forall hg0)]
          exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    rw [ofReal_integral_eq_lintegral_ofReal (g.integrable _)
      (Filter.Eventually.of_forall hg0)] at hbound
    simpa only [g, nonnegativeTruncation, BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk, ENNReal.ofReal_min, ENNReal.ofReal_coe_nnreal] using hbound
  have hsup (x : X) : (⨆ k : ℕ, min (ENNReal.ofReal (f x)) (k : ℝ≥0∞)) =
      ENNReal.ofReal (f x) := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ k : ℕ, min (ENNReal.ofReal (f x)) (k : ℝ≥0∞) ∂(μ : Measure X) := by
      apply lintegral_congr
      exact fun x => (hsup x).symm
    _ = ⨆ k : ℕ, ∫⁻ x, min (ENNReal.ofReal (f x)) (k : ℝ≥0∞) ∂(μ : Measure X) := by
      apply lintegral_iSup
      · exact fun k => hf.continuous.measurable.ennreal_ofReal.min measurable_const
      · exact fun k l h x => min_le_min_left _ (by exact_mod_cast h)
    _ ≤ _ := iSup_le fun k => by simpa using htrunc (k : ℝ≥0)
end MeasureTheory.ProbabilityMeasure
