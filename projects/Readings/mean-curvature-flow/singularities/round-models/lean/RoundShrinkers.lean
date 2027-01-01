/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigidity of embedded shrinkers with vanishing intersection form

The statements below check the sector and chord calculations, the weighted
eigenfield identities in a frame, the integral estimate using two cutoffs, and
the pointwise rigidity alternatives. The geometry of the surface, its nodal
domains and the derivation of the integration by parts laws are external.
-/

open Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace

namespace RicciFlow.MeanCurvature


open Real

/-- Center the four rays at angles -3a,-a,a,3a. The harmonic profile alternates. -/
-- BEGIN READER round_sectors
theorem round_sectors {m a : ℝ} (ha : m * a = π / 2) :
    sin (m * (-(3 * a))) = 1 ∧ sin (m * (-a)) = -1 ∧
    sin (m * a) = 1 ∧ sin (m * (3 * a)) = -1 := by
  have hb : m * (3 * a) = π + π / 2 := by linarith
  rw [mul_neg, mul_neg, sin_neg, sin_neg, hb, ha, sin_add, sin_pi,
    cos_pi, sin_pi_div_two]
  norm_num
-- END READER round_sectors

/-- The four endpoints form a trapezoid with two distinct vertical sides. -/
-- BEGIN READER round_trapezoid
theorem round_trapezoid {a : ℝ} (ha : 0 < a) (hb : a ≤ π / 4) :
    cos (3 * a) < cos a ∧ 0 < sin (3 * a) ∧ 0 < sin a := by
  have hp := Real.pi_pos
  refine ⟨cos_lt_cos_of_nonneg_of_le_pi ha.le ?_ ?_,
    sin_pos_of_pos_of_lt_pi ?_ ?_, sin_pos_of_pos_of_lt_pi ha ?_⟩ <;> linarith
-- END READER round_trapezoid

/-- The two chords cross at a unique interior parameter, with nonzero determinant. -/
-- BEGIN READER round_chords
theorem round_chords {c d s t : ℝ} (hc : c < d) (hs : 0 < s) (ht : 0 < t) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      (∀ v w : ℝ, (c + v * (d - c) = c + w * (d - c) ∧
         -s + v * (s + t) = s - w * (s + t)) ↔ (v = u ∧ w = u)) ∧
      (d - c) * (-(s + t)) - (s + t) * (d - c) < 0 := by
  have hp := add_pos hs ht
  have hdc := sub_pos.mpr hc
  refine ⟨s / (s + t), div_pos hs hp, (div_lt_one hp).mpr (by linarith), ?_, ?_⟩
  · intro v w
    constructor
    · rintro ⟨hx, hy⟩
      have he := mul_right_cancel₀ hdc.ne' (add_left_cancel hx)
      subst w
      have heq : v = s / (s + t) := (eq_div_iff hp.ne').mpr (by linarith)
      exact ⟨heq, heq⟩
    · rintro ⟨rfl, rfl⟩
      rw [div_mul_cancel₀ _ hp.ne']
      constructor <;> ring
  · linarith [mul_pos hdc hp]
-- END READER round_chords

/-- A positive leading coefficient controls a sufficiently accurate sample. -/
-- BEGIN READER round_remainder
theorem round_remainder {h c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (he : |h - c * r| ≤ c * r / 2) : 0 < h := by
  linarith [(abs_le.mp he).1, mul_pos hc hr]
-- END READER round_remainder

/-- Combining the Hessian of the support function with Simons' identity
cancels the two terms involving the square of the shape operator. -/
-- BEGIN READER round_simons
theorem round_simons (s h a b v l d : ℝ) (hess : 2 * l = v + a - 2 * h * b)
    (lap : d = l + h * b - s * a) : d - v / 2 = (1 / 2 - s) * a := by
  linarith
-- END READER round_simons

/-- The one-direction product rule for a tensor times a positive eigenfunction. -/
-- BEGIN READER round_tensor
theorem round_tensor {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h u : ℝ) (p q : V) :
    ‖u • p + h • q‖ ^ 2 - u * (u * ‖p‖ ^ 2 + 2 * h * ⟪p, q⟫) =
      h ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring
-- END READER round_tensor

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)

/-- The cutoff at twice the radius is one wherever the first cutoff changes.
No integrability hypothesis on the uncut squared curvature K is required. -/
-- BEGIN READER round_two_cutoffs
theorem round_two_cutoffs (K b u q : Y → ℝ) (e C : ℝ)
    (hK : ∀ x, 0 ≤ K x) (he : 0 ≤ e)
    (hb : ∀ x, b x = 0 ∨ (u x = 1 ∧ b x ≤ e))
    (hi : Integrable (fun x => b x * K x) μ)
    (ho : Integrable (fun x => u x ^ 2 * K x) μ)
    (hq : (∫ x, q x ∂μ) ≤ ∫ x, b x * K x ∂μ)
    (hc : (∫ x, u x ^ 2 * K x ∂μ) ≤ C) : (∫ x, q x ∂μ) ≤ e * C := by
  have h : (fun x => b x * K x) ≤ (fun x => e * (u x ^ 2 * K x)) := by
    intro x
    change b x * K x ≤ e * (u x ^ 2 * K x)
    rcases hb x with hx | ⟨hu, hbe⟩
    · rw [hx, zero_mul]
      exact mul_nonneg he (mul_nonneg (sq_nonneg _) (hK x))
    · rw [hu, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right hbe (hK x)
  have hle := integral_mono hi (ho.const_mul e) h
  rw [integral_const_mul] at hle
  exact hq.trans (hle.trans (mul_le_mul_of_nonneg_left hc he))
-- END READER round_two_cutoffs

/-- A continuous nonnegative density on a fixed patch with arbitrarily small
integral vanishes, provided the measure sees all nonempty open sets. -/
-- BEGIN READER round_patch
theorem round_patch [TopologicalSpace Y] [Measure.IsOpenPosMeasure μ]
    (q : Y → ℝ) (hq : Continuous q) (hi : Integrable q μ) (hp : ∀ x, 0 ≤ q x)
    (C : ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, (∫ x, q x ∂μ) ≤ e n * C) :
    ∀ x, q x = 0 := by
  have hz : (∫ x, q x ∂μ) ≤ 0 * C := ge_of_tendsto (he.mul_const C) hb
  rw [zero_mul] at hz
  intro x
  by_contra hne
  exact hz.not_gt (integral_pos_of_integrable_nonneg_nonzero hq hi hp hne)
-- END READER round_patch

/-- At a point, a parallel endomorphism in two dimensions commutes with
curvature. With Gauss' formula only an umbilic or a zero eigenvalue survives. -/
-- BEGIN READER round_principal
theorem round_principal {k l K h : ℝ} (hH : h = k + l)
    (gauss : K = k * l) (commute : K * k = l * K) :
    (k = h / 2 ∧ l = h / 2) ∨ (k = 0 ∧ l = h) ∨ (l = 0 ∧ k = h) := by
  have het : k * l * (k - l) = 0 := by rw [← gauss]; linarith
  rcases mul_eq_zero.mp het with hi | hj
  · rcases mul_eq_zero.mp hi with hz | hz
    · exact Or.inr (Or.inl ⟨hz, by linarith⟩)
    · exact Or.inr (Or.inr ⟨hz, by linarith⟩)
  · left
    constructor <;> linarith
-- END READER round_principal

/-- The normalized eigenvalues in these alternatives have different squared norms. -/
-- BEGIN READER round_distinguish
theorem round_distinguish {k l h : ℝ} (hp : 0 < h)
    (ha : (k = h / 2 ∧ l = h / 2) ∨ (k = 0 ∧ l = h) ∨ (l = 0 ∧ k = h)) :
    ((k ^ 2 + l ^ 2) / h ^ 2 = 1 / 2 ↔ k = l) ∧
    ((k ^ 2 + l ^ 2) / h ^ 2 = 1 ↔ k * l = 0) := by
  rw [div_eq_iff (by positivity : h ^ 2 ≠ 0), div_eq_iff (by positivity : h ^ 2 ≠ 0)]
  rcases ha with ⟨hk, hl⟩ | ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> rw [hk, hl] <;>
    constructor <;> constructor <;> intro he <;> nlinarith
-- END READER round_distinguish

/-- In the umbilic case, the drift identity for the positive constant trace
determines its value. -/
-- BEGIN READER round_trace
theorem round_trace {h : ℝ} (hp : 0 < h)
    (he : (1 / 2 - ((h / 2) ^ 2 + (h / 2) ^ 2)) * h = 0) : h = 1 := by
  have hs := (mul_eq_zero.mp he).resolve_right hp.ne'
  nlinarith
-- END READER round_trace

end RicciFlow.MeanCurvature
