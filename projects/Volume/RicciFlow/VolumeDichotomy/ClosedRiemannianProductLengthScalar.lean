/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Scalar length identities for the intrinsic orthogonal product -/
noncomputable section
open Set MeasureTheory intervalIntegral
namespace RicciFlow.VolumeDichotomy

/-- A unit calibration bounds the Euclidean norm of the two actual speeds. -/
theorem product_speed_calibration_le (α β u v : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    α * u + β * v ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have he := congrArg (fun r : ℝ => r * (u ^ 2 + v ^ 2)) h
  nlinarith only [he, sq_nonneg (β * u - α * v)]

/-- Horizontal length dominates the transverse distance; vertical displacement
is the integral of the signed vertical velocity. A unit calibration gives the
full lower bound, including opposite signs of vertical travel. -/
theorem integral_product_speed_ge_hypotenuse
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (d δ : ℝ) (hd : 0 ≤ d) (hdu : d ≤ ∫ t in (0 : ℝ)..1, u t)
    (hδ : ∫ t in (0 : ℝ)..1, v t = δ) :
    Real.sqrt (d ^ 2 + δ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt ((u t) ^ 2 + (v t) ^ 2) := by
  let R := Real.sqrt (d ^ 2 + δ ^ 2)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = d ^ 2 + δ ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg d) (sq_nonneg δ))
  have hc : Continuous (fun t => Real.sqrt ((u t) ^ 2 + (v t) ^ 2)) :=
    ((hu.pow 2).add (hv.pow 2)).sqrt
  by_cases hR : R = 0
  · change R ≤ _
    rw [hR]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => Real.sqrt_nonneg _)
  let α := d / R
  let β := δ / R
  have hα : 0 ≤ α := div_nonneg hd hR0
  have hn : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α,β]
    field_simp [hR]
    nlinarith only [hR2]
  have hdot : α * d + β * δ = R := by
    dsimp only [α,β]
    field_simp [hR]
    nlinarith only [hR2]
  have hi := intervalIntegral.integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (((hu.const_mul α).add (hv.const_mul β)).intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1) (fun t => product_speed_calibration_le α β (u t) (v t) hn)
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add ((hu.const_mul α).intervalIntegrable 0 1)
    ((hv.const_mul β).intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hδ] at hi
  change R ≤ _
  calc
    R = α * d + β * δ := hdot.symm
    _ ≤ α * (∫ t in (0 : ℝ)..1, u t) + β * δ :=
      add_le_add (mul_le_mul_of_nonneg_left hdu hα) (le_refl (β * δ))
    _ ≤ _ := hi

/-- Traveling vertically in proportion to the nonnegative horizontal speed
has exactly the Pythagorean length. This does not require nonvanishing speed
at individual parameters. -/
theorem integral_proportional_product_speed
    (u : ℝ → ℝ) (hupos : ∀ t, 0 ≤ u t)
    (δ : ℝ) (hL : 0 < ∫ t in (0 : ℝ)..1, u t) :
    let L := ∫ t in (0 : ℝ)..1, u t
    (∫ t in (0 : ℝ)..1, Real.sqrt ((u t) ^ 2 + ((δ / L) * u t) ^ 2)) =
      Real.sqrt (L ^ 2 + δ ^ 2) := by
  intro L
  have hLn : L ≠ 0 := ne_of_gt hL
  have hp (t : ℝ) : Real.sqrt ((u t) ^ 2 + ((δ / L) * u t) ^ 2) =
      Real.sqrt (1 + (δ / L) ^ 2) * u t := by
    have he : (u t) ^ 2 + ((δ / L) * u t) ^ 2 = (u t) ^ 2 * (1 + (δ / L) ^ 2) := by ring
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (hupos t)]
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul]
  change Real.sqrt (1 + (δ / L) ^ 2) * L = _
  calc
    _ = Real.sqrt (L ^ 2) * Real.sqrt (1 + (δ / L) ^ 2) := by rw [Real.sqrt_sq hL.le]; ring
    _ = Real.sqrt (L ^ 2 * (1 + (δ / L) ^ 2)) :=
      (Real.sqrt_mul (sq_nonneg L) (1 + (δ / L) ^ 2)).symm
    _ = Real.sqrt (L ^ 2 + δ ^ 2) := by
      congr 1
      field_simp [hLn]

/-- The primitive needed for the vertical lift is genuinely C¹, although the
horizontal speed is only continuous at its zeroes. -/
theorem continuous_speed_primitive_contDiff_one (u : ℝ → ℝ) (hu : Continuous u) :
    ContDiff ℝ 1 (fun t => ∫ s in (0 : ℝ)..t, u s) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hu.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt, ?_⟩
  have he : deriv (fun t => ∫ s in (0 : ℝ)..t, u s) = u := by
    funext t
    exact (hu.integral_hasStrictDerivAt 0 t).hasDerivAt.deriv
  rw [he]
  exact hu

end RicciFlow.VolumeDichotomy
