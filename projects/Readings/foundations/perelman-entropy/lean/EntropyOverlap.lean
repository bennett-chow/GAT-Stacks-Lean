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
# Local Fisher and entropy estimates

The first lemma controls the cross term when cutting off the Hessian
square. The remaining lemmas compare the means of two log potentials
via the common part of the underlying probabilities.
-/

noncomputable section

open MeasureTheory Real

namespace RicciFlow.Bamler.EntropyOverlap

/-- With a cutoff w and derivative factor c, retain the entire
coefficient of the derivative square wherever w equals one. -/
-- BEGIN READER cutoff_square
theorem cutoff_square {w c : ℝ} (hc : c ^ 2 = w * (1 - w)) (X Y : ℝ) :
    2 * w ^ 2 * X ^ 2 - 2 * Y ^ 2 ≤ 2 * w * X ^ 2 - 4 * c * X * Y := by
  have he := congrArg (fun r : ℝ => r * X ^ 2) hc
  linarith only [he, sq_nonneg (c * X - Y)]
-- END READER cutoff_square

/-- The smaller density pays for a logarithmic difference, including at zeros. -/
-- BEGIN READER density_log_gap
theorem density_log_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y * |log x - log y| ≤ |x - y| := by
  have step {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      min s t * |log s - log t| ≤ |s - t| := by
    rw [min_eq_left hst]
    rcases hs.eq_or_lt with h|h
    · simp [← h]
    have ht := h.trans_le hst
    have hi := log_le_sub_one_of_pos (div_pos ht h)
    rw [log_div ht.ne' h.ne'] at hi
    have hm := mul_le_mul_of_nonneg_left hi h.le
    rw [mul_sub s (t / s), mul_div_cancel₀ _ h.ne'] at hm
    rw [abs_sub_comm (log s), abs_of_nonneg (sub_nonneg.mpr (log_le_log h hst)),
      abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
    linarith
  rcases le_total x y with h|h
  · exact step hx h
  rw [min_comm, abs_sub_comm (log x), abs_sub_comm x]
  exact step hy h
-- END READER density_log_gap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k w z : Ω → ℝ} {d : ℝ}

/-- The contribution of a subdensity of mass d, using the full second moment. -/
-- BEGIN READER remainder_moment
theorem remainder_moment (hw : Integrable w μ)
    (hz : Integrable (fun y => w y * z y) μ)
    (hs : Integrable (fun y => k y * z y ^ 2) μ)
    (hb : ∀ y, w y ∈ Set.Icc 0 (k y)) (hd : ∫ y, w y ∂μ = d) :
    |∫ y, w y * z y ∂μ| ≤ √(d * ∫ y, k y * z y ^ 2 ∂μ) := by
  have hall (t : ℝ) : 0 ≤ d * (t * t) + (-2 * ∫ y, w y * z y ∂μ) * t +
      ∫ y, k y * z y ^ 2 ∂μ := by
    have hi : 0 ≤ ∫ y, t ^ 2 * w y - 2 * t * (w y * z y) + k y * z y ^ 2 ∂μ := by
      apply integral_nonneg
      intro y
      simp only [Pi.zero_apply]
      linarith only [mul_nonneg (hb y).1 (sq_nonneg (t - z y)),
        mul_nonneg (sub_nonneg.mpr (hb y).2) (sq_nonneg (z y))]
    have hp : Integrable (fun y => t ^ 2 * w y - 2 * t * (w y * z y)) μ :=
      (hw.const_mul _).sub (hz.const_mul _)
    rw [integral_add hp hs,
      integral_sub (hw.const_mul _) (hz.const_mul _), integral_const_mul,
      integral_const_mul, hd] at hi
    linarith
  have he := discrim_le_zero hall
  unfold discrim at he
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  linarith
-- END READER remainder_moment
/-- A comparison of the two means a and b. The inputs include the mass
of the common part and the centering and integrability conditions.
At zero density the value of a log potential is immaterial. -/
-- BEGIN READER entropy_overlap
theorem entropy_overlap {l η v : Ω → ℝ} {a b c : ℝ}
    (hk : Integrable k μ) (hl : Integrable l μ) (hm : Integrable η μ)
    (hk₀ : ∀ y, 0 ≤ k y) (hl₀ : ∀ y, 0 ≤ l y) (hη : ∀ y, η y = min (k y) (l y))
    (hk₁ : ∫ y, k y ∂μ = 1) (hl₁ : ∫ y, l y ∂μ = 1)
    (hm₁ : ∫ y, η y ∂μ = 1 - d) (hd : ∫ y, |k y - l y| ∂μ = 2 * d)
    (hf : ∀ y, a + z y = -log (k y) - c) (hg : ∀ y, b + v y = -log (l y) - c)
    (hz : Integrable (fun y => k y * z y) μ) (hv : Integrable (fun y => l y * v y) μ)
    (hz₀ : ∫ y, k y * z y ∂μ = 0) (hv₀ : ∫ y, l y * v y ∂μ = 0)
    (hzη : Integrable (fun y => η y * z y) μ) (hvη : Integrable (fun y => η y * v y) μ)
    (hs : Integrable (fun y => k y * z y ^ 2) μ)
    (ht : Integrable (fun y => l y * v y ^ 2) μ) :
    (1 - d) * |a - b| ≤ 2 * d + √(d * ∫ y, k y * z y ^ 2 ∂μ) +
      √(d * ∫ y, l y * v y ^ 2 ∂μ) := by
  have part {p u : Ω → ℝ} (hp : Integrable p μ) (hp₁ : ∫ y, p y ∂μ = 1)
      (hb : ∀ y, η y ∈ Set.Icc 0 (p y))
      (hu : Integrable (fun y => p y * u y) μ) (hu₀ : ∫ y, p y * u y ∂μ = 0)
      (huη : Integrable (fun y => η y * u y) μ)
      (hsq : Integrable (fun y => p y * u y ^ 2) μ) :
      |∫ y, η y * u y ∂μ| ≤ √(d * ∫ y, p y * u y ^ 2 ∂μ) := by
    have hw : Integrable (fun y => p y - η y) μ := hp.sub hm
    have hw₁ : ∫ y, p y - η y ∂μ = d := by
      rw [integral_sub hp hm, hp₁, hm₁]
      ring
    have hw₂ : Integrable (fun y => (p y - η y) * u y) μ := by
      simp only [sub_mul]
      exact hu.sub huη
    have hj := remainder_moment hw hw₂ hsq
      (fun y => ⟨sub_nonneg.mpr (hb y).2, sub_le_self _ (hb y).1⟩) hw₁
    simp only [sub_mul, integral_sub hu huη, hu₀, zero_sub, abs_neg] at hj
    exact hj
  have h₀ (y) : 0 ≤ η y := (hη y).symm ▸ le_min (hk₀ y) (hl₀ y)
  have hi := part hk hk₁ (fun y => ⟨h₀ y, (hη y).le.trans (min_le_left _ _)⟩)
    hz hz₀ hzη hs
  have hj := part hl hl₁ (fun y => ⟨h₀ y, (hη y).le.trans (min_le_right _ _)⟩)
    hv hv₀ hvη ht
  have hp : Integrable (fun y => (a - b) * η y + η y * z y) μ :=
    (hm.const_mul _).add hzη
  have hq : |∫ y, (a - b) * η y + η y * z y - η y * v y ∂μ| ≤ 2 * d := by
    rw [← hd]
    apply le_trans abs_integral_le_integral_abs
    apply integral_mono (hp.sub hvη).abs (hk.sub hl).abs
    intro y
    have he : (a - b) * η y + η y * z y - η y * v y =
        η y * ((a + z y) - (b + v y)) := by ring
    simp only [Pi.sub_apply]
    rw [he, hf, hg, show -log (k y) - c - (-log (l y) - c) =
      -(log (k y) - log (l y)) by ring, abs_mul, abs_of_nonneg (h₀ y), abs_neg, hη]
    exact density_log_gap (hk₀ y) (hl₀ y)
  rw [integral_sub hp hvη, integral_add (hm.const_mul _) hzη, integral_const_mul, hm₁] at hq
  have hpos : 0 ≤ 1 - d := hm₁ ▸ integral_nonneg h₀
  rw [← abs_of_nonneg hpos, ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hi).1, (abs_le.mp hi).2, (abs_le.mp hj).1,
    (abs_le.mp hj).2, (abs_le.mp hq).1, (abs_le.mp hq).2]
-- END READER entropy_overlap

end RicciFlow.Bamler.EntropyOverlap
