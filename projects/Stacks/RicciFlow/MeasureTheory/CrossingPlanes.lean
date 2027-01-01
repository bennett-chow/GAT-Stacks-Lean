/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # The monotonicity identity on two crossing planes in `ℝ⁴`

This file checks the worked example on the page
`/threetheorems/geometric-measure-theory/monotonicity.html#check`.

In `ℝ⁴` take the plane `P = span{e₀, e₁}` and the parallel translate
`Q = {(1, 0, y₂, y₃)}` of `span{e₂, e₃}`, at distance one from the centre `p = 0 ∈ P`.
Let `μ` be area on `P ∪ Q` and `A(t) = μ(B_t(0)) / t²` the mass ratio (`m = 2`).

* Geometry (`norm_sq_of_mem_plane`, `mem_closedBall_iff_of_mem_plane`). A point of `Q` with
  planar polar radius `ρ`, `ρ² = y₂² + y₃²`, about the foot `(1,0,0,0)` has `r² = 1 + ρ²`.
  So `Q ∩ B_b(0)` is the disk `ρ² ≤ b² − 1`, and it is empty when `b < 1`.
* The right side of the monotonicity identity (`integral_two_pi_rho_div_sq`). Only `Q`
  contributes; there `|z^⊥|² = 1` and the weight is `r^{-4}`. In polar coordinates it is
  `∫₀^{√(b²−1)} 2πρ / (1 + ρ²)² dρ = π (1 − b⁻²)` for `b ≥ 1`
  (antiderivative `−π / (1 + ρ²)`).
* The left side (`massRatio_eq`, `massRatio_sub_one_eq_integral_div_pi`). For `b ≥ 1`,
  `μ(B_b) = πb² + π(b² − 1)`, so `A(b) / π = 2 − b⁻²`, and `A(1) / π = 1`. Dividing the
  right side by `π = ω₂` recovers exactly the increase `A(b)/π − A(1)/π = 1 − b⁻²`.
-/

namespace RicciFlow.MeasureTheory.CrossingPlanes

/-- The derivative of the antiderivative `ρ ↦ −π / (1 + ρ²)` is the polar integrand
`2πρ / (1 + ρ²)²` of the monotonicity identity on the plane `Q`. -/
theorem hasDerivAt_neg_pi_div (ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => -Real.pi / (1 + ρ ^ 2))
      (2 * Real.pi * ρ / (1 + ρ ^ 2) ^ 2) ρ := by
  have h1 : (1 + ρ ^ 2) ≠ 0 := by positivity
  have hd : HasDerivAt (fun ρ : ℝ => 1 + ρ ^ 2) (2 * ρ) ρ := by
    simpa using HasDerivAt.const_add 1 (hasDerivAt_pow 2 ρ)
  convert HasDerivAt.fun_div (hasDerivAt_const ρ (-Real.pi)) hd h1 using 1
  field_simp
  ring

/-- **Right side of the monotonicity identity on the crossing.** For `b ≥ 1`,
`∫₀^{√(b²−1)} 2πρ / (1 + ρ²)² dρ = π (1 − b⁻²)`.

Here `ρ` is the planar polar radius in `Q` about the foot of the perpendicular from `0`, the
integrand is `|z^⊥|² / r⁴ = 1 / (1 + ρ²)²` times the polar area factor `2πρ`, and the upper limit
is the radius of the disk `Q ∩ B_b(0)`. The hypothesis `1 ≤ b` makes `b² − 1 ≥ 0`, so that
`√(b² − 1)² = b² − 1`; without it the formula is false (it would be negative). -/
theorem integral_two_pi_rho_div_sq {b : ℝ} (hb : 1 ≤ b) :
    ∫ ρ in (0 : ℝ)..Real.sqrt (b ^ 2 - 1), 2 * Real.pi * ρ / (1 + ρ ^ 2) ^ 2 =
      Real.pi * (1 - (b ^ 2)⁻¹) := by
  have hcont : Continuous fun ρ : ℝ => 2 * Real.pi * ρ / (1 + ρ ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun ρ => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hasDerivAt_neg_pi_div ρ)
    (hcont.intervalIntegrable _ _)]
  have hs : Real.sqrt (b ^ 2 - 1) ^ 2 = b ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hb0 : b ≠ 0 := (by linarith : (0 : ℝ) < b).ne'
  simp only [hs]
  field_simp
  ring

/-- **Mass ratio of the union.** For `b ≥ 1` the area of `(P ∪ Q) ∩ B_b(0)` is
`πb² + π(b² − 1)` (a full disk in `P`, the disk of radius `√(b² − 1)` in `Q`), and dividing by
`ω₂ b² = πb²` gives `2 − b⁻²`. The hypothesis `1 ≤ b` is used only to know `b ≠ 0`; it is the
range where the area formula for `Q` holds. -/
theorem massRatio_eq {b : ℝ} (hb : 1 ≤ b) :
    (Real.pi * b ^ 2 + Real.pi * (b ^ 2 - 1)) / (Real.pi * b ^ 2) = 2 - (b ^ 2)⁻¹ := by
  have hb0 : b ≠ 0 := (by linarith : (0 : ℝ) < b).ne'
  field_simp
  ring

/-- **The identity checks.** For `b ≥ 1`, the increase of the normalized mass ratio from
`s = 1` to `b` equals the right side of the monotonicity identity divided by `π = ω₂`.
Both sides equal `1 − b⁻²`. -/
theorem massRatio_sub_one_eq_integral_div_pi {b : ℝ} (hb : 1 ≤ b) :
    (Real.pi * b ^ 2 + Real.pi * (b ^ 2 - 1)) / (Real.pi * b ^ 2) -
        (Real.pi * 1 ^ 2 + Real.pi * (1 ^ 2 - 1)) / (Real.pi * 1 ^ 2) =
      (∫ ρ in (0 : ℝ)..Real.sqrt (b ^ 2 - 1), 2 * Real.pi * ρ / (1 + ρ ^ 2) ^ 2) / Real.pi := by
  rw [massRatio_eq hb, massRatio_eq le_rfl, integral_two_pi_rho_div_sq hb]
  field_simp
  ring

/-- **Distance from the centre on `Q`.** A point `x = (1, 0, x₂, x₃)` of the plane `Q` has
`‖x‖² = 1 + ρ²` with `ρ² = x₂² + x₃²`: the `1` is `|z^⊥|²`, the squared distance from `x` to the
parallel plane `span{e₂, e₃}` through `0`. -/
theorem norm_sq_of_mem_plane (x : EuclideanSpace ℝ (Fin 4)) (h0 : x 0 = 1) (h1 : x 1 = 0) :
    ‖x‖ ^ 2 = 1 + (x 2 ^ 2 + x 3 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h0, h1]
  ring

/-- **`Q ∩ B_b(0)` is a disk.** A point `x = (1, 0, x₂, x₃)` of `Q` lies in the closed ball of
radius `b` about `0` exactly when `b ≥ 0` and `x₂² + x₃² ≤ b² − 1`. So the slice is the disk of
radius `√(b² − 1)` about `(1, 0, 0, 0)` when `b ≥ 1`, and it is empty when `b < 1`. -/
theorem mem_closedBall_iff_of_mem_plane {b : ℝ} (x : EuclideanSpace ℝ (Fin 4))
    (h0 : x 0 = 1) (h1 : x 1 = 0) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) b ↔
      0 ≤ b ∧ x 2 ^ 2 + x 3 ^ 2 ≤ b ^ 2 - 1 := by
  rw [mem_closedBall_zero_iff]
  have hn := norm_sq_of_mem_plane x h0 h1
  have hx := norm_nonneg x
  constructor
  · intro h
    exact ⟨hx.trans h, by nlinarith⟩
  · rintro ⟨hb, h⟩
    nlinarith

end RicciFlow.MeasureTheory.CrossingPlanes
