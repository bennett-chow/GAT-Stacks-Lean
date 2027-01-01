/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Entropy localization on one observation slice

The weight is the square of a cutoff. The centered variable is the
logarithmic potential minus its expectation. The final estimate uses the
energy bound and a localized logarithmic Sobolev inequality as inputs.
-/

noncomputable section

open MeasureTheory Real

namespace RicciFlow.Bamler.LocalNash

/-- One component of the gradient of a product with a cosine cutoff. -/
-- BEGIN READER cutoff_rotation
theorem cutoff_rotation {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (u v : ℝ) :
    (c * u - s * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  have e : (c * u - s * v) ^ 2 + (s * u + c * v) ^ 2 =
      (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) := by ring
  rw [h, one_mul] at e
  linarith [sq_nonneg (s * u + c * v)]
-- END READER cutoff_rotation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r z : Ω → ℝ} {m : ℝ}

/-- The logarithm of the retained mass cancels the cutoff entropy from above.
Zeros of the weight contribute zero. -/
-- BEGIN READER cutoff_log_mass
theorem cutoff_log_mass (hr : Integrable r μ) (hr₀ : ∀ y, 0 ≤ r y)
    (hm : ∫ y, r y ∂μ = m) (hp : 0 < m)
    (hl : Integrable (fun y => r y * log (r y)) μ) :
    m * log m ≤ ∫ y, r y * log (r y) ∂μ := by
  have hpt (y : Ω) : (1 + log m) * r y - m ≤ r y * log (r y) := by
    rcases (hr₀ y).eq_or_lt with h|h
    · simp [← h, hp.le]
    have hlog := log_le_sub_one_of_pos (div_pos hp h)
    rw [log_div hp.ne' h.ne'] at hlog
    have he := mul_le_mul_of_nonneg_left hlog h.le
    rw [mul_sub (r y) (m / r y), mul_div_cancel₀ _ h.ne'] at he
    linarith
  have hi := integral_mono ((hr.const_mul (1 + log m)).sub (integrable_const m)) hl hpt
  change (∫ y, (1 + log m) * r y - m ∂μ) ≤ _ at hi
  rw [integral_sub (hr.const_mul (1 + log m)) (integrable_const m),
    integral_const_mul, hm, integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  linarith
-- END READER cutoff_log_mass

/-- A centered test against a weight in the unit interval. The square of
the covariance is bounded by the second moment times the Bernoulli variance. -/
-- BEGIN READER cutoff_covariance
theorem cutoff_covariance (hr : Integrable r μ) (hz : Integrable z μ)
    (hs : Integrable (fun y => z y ^ 2) μ)
    (hc : Integrable (fun y => r y * z y) μ) (hb : ∀ y, r y ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∫ y, r y ∂μ = m) (h₀ : ∫ y, z y ∂μ = 0) :
    (∫ y, r y * z y ∂μ) ^ 2 ≤ m * (1 - m) * ∫ y, z y ^ 2 ∂μ := by
  have hall (t : ℝ) : 0 ≤ m * (1 - m) * (t * t) +
      (-2 * ∫ y, r y * z y ∂μ) * t + ∫ y, z y ^ 2 ∂μ := by
    have hi : 0 ≤ ∫ y, t ^ 2 * (1 - 2 * m) * r y + (t * m) ^ 2 +
        2 * t * m * z y - 2 * t * (r y * z y) + z y ^ 2 ∂μ := by
      apply integral_nonneg
      intro y
      simp only [Pi.zero_apply]
      have hv := mul_nonneg (hb y).1 (sub_nonneg.mpr (hb y).2)
      linarith only [sq_nonneg (t * (r y - m) - z y), mul_nonneg (sq_nonneg t) hv]
    have ha : Integrable (fun y => t ^ 2 * (1 - 2 * m) * r y + (t * m) ^ 2) μ :=
      (hr.const_mul (t ^ 2 * (1 - 2 * m))).add (integrable_const ((t * m) ^ 2))
    have hd : Integrable (fun y => t ^ 2 * (1 - 2 * m) * r y + (t * m) ^ 2 +
        2 * t * m * z y) μ := ha.add (hz.const_mul (2 * t * m))
    have hi₁ : Integrable (fun y => t ^ 2 * (1 - 2 * m) * r y + (t * m) ^ 2 +
        2 * t * m * z y - 2 * t * (r y * z y)) μ := hd.sub (hc.const_mul (2 * t))
    rw [integral_add hi₁ hs,
      integral_sub hd (hc.const_mul (2 * t)), integral_add ha (hz.const_mul (2 * t * m)),
      integral_add (hr.const_mul _) (integrable_const _), integral_const,
      integral_const_mul, integral_const_mul, integral_const_mul, hm, h₀] at hi
    simp only [probReal_univ, one_smul] at hi
    linarith
  have hd := discrim_le_zero hall
  unfold discrim at hd
  linarith
-- END READER cutoff_covariance

/-- Given a bound on the energy cost and the localized inequality, control
the negative mean entropy. The variance input is the actual second moment
of the centered variable. -/
-- BEGIN READER localized_deficit
theorem localized_deficit (hr : Integrable r μ) (hz : Integrable z μ)
    (hs : Integrable (fun y => z y ^ 2) μ)
    (hc : Integrable (fun y => r y * z y) μ)
    (hl : Integrable (fun y => r y * log (r y)) μ)
    (hb : ∀ y, r y ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∫ y, r y ∂μ = m) (hp : 0 < m) (h₀ : ∫ y, z y ∂μ = 0)
    {N a I e : ℝ} (hi : I ≤ a + e)
    (hloc : 0 ≤ I + m * (N - a) + (∫ y, r y * z y ∂μ) -
      (∫ y, r y * log (r y) ∂μ) + m * log m) :
    m * (-N) ≤ (1 - m) * a + e + √(m * (1 - m) * ∫ y, z y ^ 2 ∂μ) := by
  have hj := cutoff_log_mass hr (fun y => (hb y).1) hm hp hl
  have hv := cutoff_covariance hr hz hs hc hb hm h₀
  have hu := sqrt_le_sqrt hv
  rw [sqrt_sq_eq_abs] at hu
  linarith only [hi, hloc, hj, (le_abs_self _).trans hu]
-- END READER localized_deficit

end RicciFlow.Bamler.LocalNash
