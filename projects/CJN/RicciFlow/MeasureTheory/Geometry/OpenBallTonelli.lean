/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Measurability and Tonelli identities for actual open-ball kernels.
Strict distance inequalities retain the intended open-ball measure even when
there are atoms on spheres. No boundary-null hypothesis is assumed. -/

noncomputable section
open Set Metric
open scoped ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Integrating a measurable nonnegative function over a moving open ball
is measurable in its center for an s-finite measure. -/
theorem measurable_lintegral_openBall (μ : Measure X) [SFinite μ]
    {F : X → ℝ≥0∞} (hF : Measurable F) (r : ℝ) :
    Measurable (fun x => ∫⁻ y in ball x r, F y ∂μ) := by
  classical
  let f : X → X → ℝ≥0∞ := fun x y => if dist x y < r then F y else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
      (hF.comp measurable_snd) measurable_const
  have he (x : X) : f x = (ball x r).indicator F := by
    funext y
    simp only [f, indicator, mem_ball, dist_comm (x := x) (y := y)]
  have hm := hf.lintegral_prod_right (ν := μ)
  simpa only [he, lintegral_indicator isOpen_ball.measurableSet] using hm

/-- The actual mass of a moving open ball is a measurable function. -/
theorem measurable_measure_openBall (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ (ball x r)) := by
  simpa using measurable_lintegral_openBall μ (measurable_const (a := (1 : ℝ≥0∞))) r

/-- Tonelli with a strict distance kernel exchanges the center and point
integrals without discarding sphere atoms. Both weights and both actual
measures are retained; all quantities may take the value infinity. -/
theorem lintegral_mul_lintegral_openBall_swap (μ ν : Measure X) [SFinite μ] [SFinite ν]
    {A F : X → ℝ≥0∞} (hA : Measurable A) (hF : Measurable F) (r : ℝ) :
    (∫⁻ x, A x * (∫⁻ y in ball x r, F y ∂ν) ∂μ) =
      ∫⁻ y, F y * (∫⁻ x in ball y r, A x ∂μ) ∂ν := by
  classical
  let f : X → X → ℝ≥0∞ := fun x y => if dist x y < r then A x * F y else 0
  have hf : Measurable (Function.uncurry f) :=
    Measurable.ite (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
      ((hA.comp measurable_fst).mul (hF.comp measurable_snd)) measurable_const
  have hleft (x : X) : (∫⁻ y, f x y ∂ν) = A x * (∫⁻ y in ball x r, F y ∂ν) := by
    have he : f x = (ball x r).indicator (fun y => A x * F y) := by
      funext y
      simp only [f, indicator, mem_ball, dist_comm (x := x) (y := y)]
    rw [he, lintegral_indicator isOpen_ball.measurableSet, lintegral_const_mul _ hF]
  have hright (y : X) : (∫⁻ x, f x y ∂μ) = F y * (∫⁻ x in ball y r, A x ∂μ) := by
    have he : (fun x => f x y) = (ball y r).indicator (fun x => A x * F y) := by
      funext x
      simp only [f, indicator, mem_ball]
    rw [he, lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hA, mul_comm]
  calc
    _ = ∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ := lintegral_congr (fun x => (hleft x).symm)
    _ = ∫⁻ y, ∫⁻ x, f x y ∂μ ∂ν := lintegral_lintegral_swap hf.aemeasurable
    _ = _ := lintegral_congr hright

/-- A positive lower ball mass and a weighted upper growth bound control
the integral of actual ball averages. No pointwise upper growth estimate
where F vanishes is needed. -/
theorem lintegral_ball_average_le_of_weighted_growth (μ : Measure X) [SFinite μ]
    {S : Set X} (hS : MeasurableSet S) {F : X → ℝ≥0∞} (hF : Measurable F)
    (r : ℝ) {a b : ℝ≥0} (ha : 0 < a)
    (hlower : ∀ x ∈ S, (a : ℝ≥0∞) ≤ μ (ball x r))
    (hupper : ∀ᵐ y ∂μ, μ (ball y r) * F y ≤ (b : ℝ≥0∞) * F y) :
    (∫⁻ x in S, (μ (ball x r))⁻¹ * (∫⁻ y in ball x r, F y ∂μ) ∂μ) ≤
      (a : ℝ≥0∞)⁻¹ * b * ∫⁻ y, F y ∂μ := by
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  have hswap : (∫⁻ x in S, ∫⁻ y in ball x r, F y ∂μ ∂μ) =
      ∫⁻ y, F y * (μ.restrict S) (ball y r) ∂μ := by
    simpa using lintegral_mul_lintegral_openBall_swap (μ.restrict S) μ
      (measurable_const (a := (1 : ℝ≥0∞))) hF r
  calc
    _ ≤ ∫⁻ x in S, (a : ℝ≥0∞)⁻¹ * (∫⁻ y in ball x r, F y ∂μ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      exact mul_le_mul' (ENNReal.inv_le_inv.mpr (hlower x hx)) le_rfl
    _ = (a : ℝ≥0∞)⁻¹ * (∫⁻ x in S, ∫⁻ y in ball x r, F y ∂μ ∂μ) :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr ha0)
    _ = (a : ℝ≥0∞)⁻¹ * ∫⁻ y, F y * (μ.restrict S) (ball y r) ∂μ := by rw [hswap]
    _ ≤ (a : ℝ≥0∞)⁻¹ * ∫⁻ y, (b : ℝ≥0∞) * F y ∂μ := by
      apply mul_le_mul' le_rfl (lintegral_mono_ae _)
      filter_upwards [hupper] with y hy
      have hh := mul_le_mul' (Measure.restrict_le_self (μ := μ) (s := S) (ball y r))
        (le_rfl : F y ≤ F y)
      calc
        F y * (μ.restrict S) (ball y r) = (μ.restrict S) (ball y r) * F y := mul_comm _ _
        _ ≤ μ (ball y r) * F y := hh
        _ ≤ _ := hy
    _ = _ := by rw [lintegral_const_mul _ hF, mul_assoc]

end MeasureTheory
