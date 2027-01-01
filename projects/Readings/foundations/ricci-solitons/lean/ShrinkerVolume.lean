/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Finite mass from a cutoff moment inequality

The book derives the moment inequality and the scale derivative by integration
by parts on a gradient shrinker. Here the measure can be arbitrary.
-/

namespace RicciFlow.Geometry.ShrinkerVolume

open MeasureTheory Set Filter

/-- Derivative of the normalized mass on the round three-dimensional cylinder. -/
-- BEGIN READER cylinder_derivative
theorem cylinder_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 2 / s * Real.exp (-1 / s))
      (2 * Real.exp (-1 / t) * (1 - t) / t ^ 3) t := by
  have h (c : ℝ) := (hasDerivAt_const t c).div (hasDerivAt_id' t) ht.ne'
  convert (h 2).mul (h (-1)).exp using 1
  simp only [Pi.div_apply]
  field_simp
  ring
-- END READER cylinder_derivative

/-- The trace and conservation identities give the scalar term in the divergence. -/
-- BEGIN READER drift_identity
theorem drift_identity {L R G f k t : ℝ} (hL : R + L = k) (hG : R + G = f) :
    L - G / t = k - f / t - (1 - 1 / t) * R := by
  rw [← hL, ← hG]
  simp only [div_eq_mul_inv]
  ring
-- END READER drift_identity

/-- A cutoff first moment bounded by k times the cutoff mass forces finite total mass.
The functions u are the truncated densities. Only local integrability is assumed. -/
-- BEGIN READER finite_mass
theorem finite_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ} {k : ℝ} (hk : 0 ≤ k) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hw : ∀ x, 0 ≤ w x) (hloc : ∀ r, IntegrableOn w {x | f x ≤ r} μ)
    (hcut : ∀ r : ℝ, ∃ u : X → ℝ, Integrable u μ ∧ Integrable (fun x => f x * u x) μ ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ w x) ∧ (∀ x, f x ≤ r → u x = w x) ∧
      (∫ x, f x * u x ∂μ) ≤ k * ∫ x, u x ∂μ) : Integrable w μ := by
  let s := fun r : ℝ => {x | f x ≤ r}
  have hm (r : ℝ) : MeasurableSet (s r) := measurableSet_le hf measurable_const
  have hc : AECover μ atTop s :=
    ⟨ae_of_all _ fun x => eventually_ge_atTop (f x), hm⟩
  let v := (s (k + 1)).indicator w
  have hv : Integrable v μ := (integrable_indicator_iff (hm _)).mpr (hloc _)
  apply hc.integrable_of_integral_bounded_of_nonneg_ae ((k + 1) * ∫ x, v x ∂μ)
    hloc (ae_of_all _ hw)
  filter_upwards with r
  obtain ⟨u, hu, hfu, hb, heq, hmom⟩ := hcut r
  have hmass : (∫ x in s r, w x ∂μ) ≤ ∫ x, u x ∂μ := by
    refine le_trans (setIntegral_mono_on (hloc r) hu.integrableOn (hm r) ?_)
      (setIntegral_le_integral hu (ae_of_all _ fun x => (hb x).1))
    exact fun x hx => (heq x hx).ge
  have hcomp : ∀ x, (k + 1) * u x - f x * u x ≤ (k + 1) * v x := by
    intro x
    by_cases h : x ∈ s (k + 1)
    · rw [show v x = w x from indicator_of_mem h w]
      exact (sub_le_self _ (mul_nonneg (hf0 x) (hb x).1)).trans
        (mul_le_mul_of_nonneg_left (hb x).2 (by positivity))
    · rw [show v x = 0 from indicator_of_notMem h w, mul_zero, sub_nonpos]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge h) (hb x).1
  have hi := integral_mono ((hu.const_mul (k + 1)).sub hfu) (hv.const_mul (k + 1)) hcomp
  simp only [Pi.sub_apply, integral_sub (hu.const_mul (k + 1)) hfu, integral_const_mul] at hi
  linarith
-- END READER finite_mass

/-- Scale comparison from the differentiated cutoff identity with nonnegative errors. -/
-- BEGIN READER scaled_mass
theorem scaled_mass {I C B : ℝ → ℝ} {k : ℝ}
    (hC : ∀ t ≥ 1, 0 ≤ C t) (hB : ∀ t ≥ 1, 0 ≤ B t)
    (hd : ∀ t ≥ 1, HasDerivAt I ((k * I t - (1 - 1 / t) * C t - B t) / t) t) :
    AntitoneOn (fun t : ℝ => t ^ (-k) * I t) (Ici 1) := by
  have dh (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt (fun s : ℝ => s ^ (-k) * I s)
        (-(t ^ (-k) / t) * ((1 - 1 / t) * C t + B t)) t := by
    have hp : 0 < t := by linarith
    convert (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hp.ne')).mul (hd t ht) using 1
    rw [Real.rpow_sub_one hp.ne']
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dh t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have h : 1 ≤ t := interior_subset ht
  have hp : 0 < t := by linarith
  rw [(dh t h).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using h)))
      (hC t h)) (hB t h))
-- END READER scaled_mass

/-- Compare two exponential weights on any measurable region above potential a. -/
-- BEGIN READER tail_mass
theorem tail_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {s : Set X} {a t : ℝ} (ht : 1 ≤ t) (hs : MeasurableSet s)
    (ha : ∀ x ∈ s, a ≤ f x) (h1 : Integrable (fun x => Real.exp (-f x)) μ)
    (hi : Integrable (fun x => Real.exp (-f x / t)) μ) :
    (∫ x in s, Real.exp (-f x) ∂μ) ≤
      Real.exp (-(1 - 1 / t) * a) * ∫ x, Real.exp (-f x / t) ∂μ := by
  have hp : 0 < t := by linarith
  have he : 0 ≤ 1 - 1 / t := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using ht))
  have h := hi.const_mul (Real.exp (-(1 - 1 / t) * a))
  rw [← integral_const_mul]
  refine le_trans (setIntegral_mono_on h1.integrableOn h.integrableOn hs ?_)
    (setIntegral_le_integral h (ae_of_all _ fun x => by dsimp; positivity))
  intro x hx
  simp only [← Real.exp_add, Real.exp_le_exp]
  have hax := mul_le_mul_of_nonneg_left (ha x hx) he
  simp only [div_eq_mul_inv] at hax ⊢
  linarith
-- END READER tail_mass

end RicciFlow.Geometry.ShrinkerVolume
