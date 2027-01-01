/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.LocalTwoDimensionalMorrey

/-! # Physical-scale Morrey from actual fourth derivative energy

The fourth-root seminorm bound and local measurability are derived. No global
smooth extension or pulled-back seminorm bound is supplied by the caller.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Topology
namespace RicciFlow.Analysis.Sobolev

/-- Convert a genuine nonnegative fourth-energy bound to the actual L4
seminorm. Strong measurability is explicit here and derived in the local
smooth application below. -/
theorem eLpNorm_fourth_toReal_le_of_nonnegative_energy
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ x, 0 ≤ f x)
    {H : ℝ} (hH : 0 ≤ H) (henergy : (∫⁻ x, ENNReal.ofReal (f x ^ 4) ∂μ) ≤
      ENNReal.ofReal H) :
    (eLpNorm f 4 μ).toReal ≤ H ^ (1 / 4 : ℝ) := by
  have heq (x : α) : ‖f x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (f x ^ 4) := by
    rw [Real.enorm_eq_ofReal (hf₀ x)]
    calc
      ENNReal.ofReal (f x) ^ (4 : ℝ) = ENNReal.ofReal (f x) ^ (4 : ℕ) :=
        ENNReal.rpow_natCast _ 4
      _ = ENNReal.ofReal (f x ^ 4) := (ENNReal.ofReal_pow (hf₀ x) 4).symm
  have hformula := eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hf
  norm_num only [ENNReal.toReal_ofNat] at hformula
  simp_rw [heq] at hformula
  rw [hformula, ← ENNReal.toReal_rpow]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy
  rw [ENNReal.toReal_ofReal hH] at hreal
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by norm_num)

/-- The actual derivative energy on the physical chart ball gives
`C h^(1/2) H^(1/4)`. Smoothness is needed only on the doubled local ball;
the derivative energy and the compared function are the original local ones. -/
theorem local_two_dimensional_oscillation_le_of_fourth_energy
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (c : EuclideanSpace ℝ (Fin 2))
    {h : ℝ} (hh : 0 < h) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (ball c (2 * h)))
    {H : ℝ} (hH : 0 ≤ H)
    (henergy : (∫⁻ z in ball c h, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 4)) ≤
      ENNReal.ofReal H)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball c h) (hy : y ∈ ball c h) :
    |u x - u y| ≤ twoDimensionalFourthMorreyConstant * h ^ (1 / 2 : ℝ) *
      H ^ (1 / 4 : ℝ) := by
  have hc := ((hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm).mono
    (ball_subset_ball (by linarith : h ≤ 2 * h))
  have hm : AEStronglyMeasurable (fun z => ‖fderiv ℝ u z‖)
      (volume.restrict (ball c h)) := hc.aestronglyMeasurable isOpen_ball.measurableSet
  have hb := eLpNorm_fourth_toReal_le_of_nonnegative_energy hm
    (fun z => norm_nonneg (fderiv ℝ u z)) hH henergy
  exact (local_two_dimensional_oscillation_le_fourth_gradient_norm c hh hu hx hy).trans
    (mul_le_mul_of_nonneg_left hb
      (mul_nonneg twoDimensionalFourthMorreyConstant_nonneg (Real.rpow_nonneg hh.le _)))

end RicciFlow.Analysis.Sobolev
