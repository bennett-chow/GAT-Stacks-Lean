/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.External.DeGiorgi.Oscillation.LocalJohnNirenberg
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Finite moments of a coordinate Hessian component with bounded mean oscillation -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace DifferentialGeometry.PoissonHessian

/-- Integrating an exponential distribution bound gives every positive moment, with an
explicit Gamma factor. The mass factor can be the volume of a test ball. -/
theorem lintegral_rpow_of_exponential_tail {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : AEMeasurable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    {q a : ℝ} (hq : 0 < q) (ha : 0 < a) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (ht : ∀ s : ℝ, 0 < s → μ {x | s < f x} ≤ B * ENNReal.ofReal (Real.exp (-(a*s)))) :
    (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) ≤
      ENNReal.ofReal q * B * ENNReal.ofReal ((1/a)^q * Real.Gamma q) := by
  let K (s : ℝ) := s^(q-1) * Real.exp (-(a*s))
  have hi : IntegrableOn K (Ioi 0) := by
    simpa only [K,Real.rpow_one,neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < q-1) zero_lt_one ha
  have hNN : 0 ≤ᵐ[volume.restrict (Ioi 0)] K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  have hx : (∫⁻ s in Ioi 0, ENNReal.ofReal (K s)) =
      ENNReal.ofReal ((1/a)^q * Real.Gamma q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hNN]
    exact congrArg ENNReal.ofReal (Real.integral_rpow_mul_exp_neg_mul_Ioi hq ha)
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ hf₀ hf hq,mul_assoc]
  apply mul_le_mul' le_rfl
  rw [← hx,← lintegral_const_mul' _ _ hB]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  apply (mul_le_mul' (ht s hs) le_rfl).trans_eq
  rw [mul_assoc]
  change B * _ = B * ENNReal.ofReal (s^(q-1) * Real.exp (-(a*s)))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hs) _),mul_comm (ENNReal.ofReal (s^(q-1)))]

def oscillationMoment (n : ℕ) (q M : ℝ) : ℝ :=
  q * DeGiorgi.CJN n * ((DeGiorgi.CJN n * M)^q * Real.Gamma q)

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The local John–Nirenberg inequality gives a quantitative central moment of any order
on the original ball from an oscillation bound on its sixfold enlargement. -/
theorem lintegral_oscillation_rpow_of_bmo {u : E → ℝ} {x : E} {r M q : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hq : 0 < q) (hu : Measurable u)
    (hi : IntegrableOn u (ball x (6 * r)) volume)
    (hBMO : ∀ z : E, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball x (6 * r) →
      (⨍ w in ball z s, ‖u w - ⨍ y in ball z s, u y‖) ≤ M) :
    (∫⁻ w in ball x r, ENNReal.ofReal (‖u w - ⨍ y in ball x r, u y‖ ^ q)) ≤
      ENNReal.ofReal (oscillationMoment n q M) * volume (ball x r) := by
  let S := ball x r
  let μ := volume.restrict S
  let f (z : E) := ‖u z - ⨍ y in S, u y‖
  let c := DeGiorgi.CJN n
  have hc : 0 < c := DeGiorgi.C_JN_pos n
  have hm : 0 < c*M := mul_pos hc hM
  have hF : Measurable f := (hu.sub measurable_const).norm
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hT (s : ℝ) (hs : 0 < s) :
      μ {z | s < f z} ≤ ENNReal.ofReal c * volume S * ENNReal.ofReal (Real.exp (-((c*M)⁻¹*s))) := by
    have hls := DeGiorgi.john_nirenberg_local hr hM hu hi hBMO hs
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hF),inter_comm]
    rw [show -((c*M)⁻¹*s) = -s/(c*M) by ring]
    exact hls
  have h := lintegral_rpow_of_exponential_tail μ hF.aemeasurable
    (Eventually.of_forall (fun z => norm_nonneg _)) hq (inv_pos.mpr hm)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hT
  change (∫⁻ w, ENNReal.ofReal (f w ^ q) ∂μ) ≤ ENNReal.ofReal (oscillationMoment n q M) * volume S
  apply h.trans_eq
  rw [one_div,inv_inv]
  unfold oscillationMoment
  rw [ENNReal.ofReal_mul (mul_nonneg hq.le hc.le),ENNReal.ofReal_mul hq.le]
  dsimp only [c]
  ac_rfl

end DifferentialGeometry.PoissonHessian
