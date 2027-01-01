/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Lipschitz tests and pushforwards for the dual Wasserstein distance

Bounded tests with arbitrary Lipschitz constant control their integral
differences. Consequently a Lipschitz map contracts the dual distance by its
Lipschitz constant. Both statements include constant maps and infinite
distances, with the usual convention `0 * ∞ = 0` in `ℝ≥0∞`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A bounded Lipschitz test controls its integral difference, including constant tests. -/
theorem edist_integral_le_lipschitz_mul_wassersteinOne (μ ν : ProbabilityMeasure X)
    (f : X →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    edist (∫ x, f x ∂(μ : Measure X)) (∫ x, f x ∂(ν : Measure X)) ≤
      (L : ℝ≥0∞) * wassersteinOne μ ν := by
  by_cases hL : L = 0
  · subst L
    obtain ⟨x⟩ := μ.nonempty
    have hc : f = BoundedContinuousFunction.const X (f x) := by
      ext y
      exact (LipschitzWith.zero_iff f).mp hf y x
    rw [hc]
    simp
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  let g : X →ᵇ ℝ := (L : ℝ)⁻¹ • f
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((L : ℝ)⁻¹ • f x) ((L : ℝ)⁻¹ • f y) ≤ _
    rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_nonneg L.coe_nonneg]
    simpa [mul_assoc, hLr] using
      mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.mpr L.coe_nonneg)
  have hfg : f = (L : ℝ) • g := by
    dsimp [g]
    rw [smul_smul, mul_inv_cancel₀ hLr, one_smul]
  calc
    _ = edist ((L : ℝ) • ∫ x, g x ∂(μ : Measure X))
        ((L : ℝ) • ∫ x, g x ∂(ν : Measure X)) := by
      conv_lhs => rw [hfg]
      simp only [BoundedContinuousFunction.smul_apply, integral_smul]
    _ = (L : ℝ≥0∞) * edist (∫ x, g x ∂(μ : Measure X))
        (∫ x, g x ∂(ν : Measure X)) := by
      rw [edist_smul₀]
      simp [ENNReal.smul_def]
    _ ≤ _ := mul_le_mul_right (edist_integral_le_wassersteinOne μ ν g hg) _

variable [OpensMeasurableSpace X]
variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Pushforward by an `L`-Lipschitz map multiplies dual distance by at most `L`. -/
theorem wassersteinOne_map_le (μ ν : ProbabilityMeasure X) {φ : X → Y} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) :
    wassersteinOne (μ.map φ) (ν.map φ) ≤ (L : ℝ≥0∞) * wassersteinOne μ ν := by
  apply (wassersteinOne_le_iff _ _ _).mpr
  intro f hf
  simp only [toMeasure_map]
  rw [integral_map_of_stronglyMeasurable hφ.continuous.measurable f.continuous.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hφ.continuous.measurable f.continuous.stronglyMeasurable]
  calc
    _ ≤ edist (∫ x, f (φ x) ∂(μ : Measure X)) (∫ x, f (φ x) ∂(ν : Measure X)) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := edist_integral_le_lipschitz_mul_wassersteinOne μ ν
      (f.compContinuous ⟨φ, hφ.continuous⟩) (by simpa using hf.comp hφ)

end MeasureTheory.ProbabilityMeasure
