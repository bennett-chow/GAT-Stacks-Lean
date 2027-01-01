/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive floor densities with fixed initial normalization

Only the initial slice is probability-normalized. Later masses and all
nonnegative costs have exact ratio formulas. No time derivative of the
normalizing factor is introduced; global positive profiles remain available.
-/

noncomputable section
namespace MeasureTheory
/-- Add a positive background floor and normalize once using the initial profile mass. -/
def initiallyNormalizedFloorDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : ℝ → X → ℝ) (ε s : ℝ) (x : X) : ℝ :=
  (w s x + ε) / ((∫ y, w 0 y ∂μ) + ε)

/-- A positive floor makes the density strictly positive at every point and time. -/
theorem initiallyNormalizedFloorDensity_pos
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : ℝ → X → ℝ}
    (hw : ∀ s x, 0 ≤ w s x) {ε : ℝ} (hε : 0 < ε) (s : ℝ) (x : X) :
    0 < initiallyNormalizedFloorDensity μ w ε s x := by
  exact div_pos (add_pos_of_nonneg_of_pos (hw s x) hε)
    (add_pos_of_nonneg_of_pos (integral_nonneg (hw 0)) hε)

/-- Integrability of a profile slice passes to its fixed normalization. -/
theorem integrable_initiallyNormalizedFloorDensity
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : ℝ → X → ℝ} {s : ℝ} (hw : Integrable (w s) μ) (ε : ℝ) :
    Integrable (initiallyNormalizedFloorDensity μ w ε s) μ :=
  (hw.add (integrable_const ε)).div_const _

/-- Its slice mass is the explicit ratio of profile normalizations. -/
theorem integral_initiallyNormalizedFloorDensity
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {w : ℝ → X → ℝ} {s : ℝ} (hw : Integrable (w s) μ) (ε : ℝ) :
    (∫ x, initiallyNormalizedFloorDensity μ w ε s x ∂μ) =
      ((∫ x, w s x ∂μ) + ε) / ((∫ x, w 0 x ∂μ) + ε) := by
  unfold initiallyNormalizedFloorDensity
  rw [integral_div, integral_add hw (integrable_const ε)]
  simp

/-- The density is exactly probability-normalized at the initial time. -/
theorem isProbabilityMeasure_initiallyNormalizedFloorDensity
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {w : ℝ → X → ℝ} (hw : Integrable (w 0) μ)
    (hwn : ∀ x, 0 ≤ w 0 x) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure
      (μ.withDensity (fun x => ENNReal.ofReal (initiallyNormalizedFloorDensity μ w ε 0 x))) := by
  have hd : 0 < (∫ x, w 0 x ∂μ) + ε :=
    add_pos_of_nonneg_of_pos (integral_nonneg hwn) hε
  have hn : 0 ≤ᵐ[μ] initiallyNormalizedFloorDensity μ w ε 0 :=
    Filter.Eventually.of_forall (fun x =>
      (div_pos (add_pos_of_nonneg_of_pos (hwn x) hε) hd).le)
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_initiallyNormalizedFloorDensity hw ε) hn,
    integral_initiallyNormalizedFloorDensity hw ε, div_self (ne_of_gt hd), ENNReal.ofReal_one]
end MeasureTheory
noncomputable section
namespace MeasureTheory
/-- Exact cost decomposition for a positive floor with one fixed normalization. -/
theorem lintegral_cost_add_div_const
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} {a : X → ENNReal}
    (hw : Measurable w) (hwn : ∀ x, 0 ≤ w x) (ha : Measurable a)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    (∫⁻ x, ENNReal.ofReal ((w x + ε) / c) * a x ∂μ) =
      ((∫⁻ x, ENNReal.ofReal (w x) * a x ∂μ) +
        ENNReal.ofReal ε * ∫⁻ x, a x ∂μ) / ENNReal.ofReal c := by
  have heq (x : X) : ENNReal.ofReal ((w x + ε) / c) * a x =
      (ENNReal.ofReal (w x) * a x + ENNReal.ofReal ε * a x) *
        (ENNReal.ofReal c)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_add (hwn x) hε, div_eq_mul_inv]
    ring
  have hprod : Measurable (fun x => ENNReal.ofReal (w x) * a x) :=
    hw.ennreal_ofReal.mul ha
  simp_rw [heq]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr hc))),
    lintegral_add_left hprod,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl
end MeasureTheory

