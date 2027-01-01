/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedMultiplierIntegrand

/-! # Combining the core, both weak divergences, and the joined-slope derivative -/
namespace RicciFlow.VolumeDichotomy

/-- The integral comparison uses the mixed source with a minus sign and the
common physical residual with a plus sign. After inserting the weak Bianchi
bound, the same coefficient A+L pays the lower gap and the multiplier costs. -/
theorem signed_joint_cost_after_slope_absorption
    {u θ G X c v dm A L d k b α N Y t ef ε B Q base mixed residual rest : ℝ}
    (hu : 0 ≤ u) (hθ : 0 ≤ θ) (hG : 0 ≤ G) (hX : 0 ≤ X)
    (hdm : 0 ≤ dm) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hQ : Q ≤ base + θ * (mixed - (A + L) * (X ^ 2 + (1 + k) * X * Y +
      |b| * X + |b| * Y + b ^ 2 + c) - d * (k * b ^ 2 + t * Y ^ 2 + N * X ^ 2 + α * c) +
      B * (ef + ε)))
    (hres : residual ≤ (u * θ * (A * (X ^ 2 + (1 + k) * X * Y + |b| * X +
      |b| * Y + b ^ 2 + c) + A * ef) + A * dm * (X + c * v)) * G)
    (hpaid : u * base + (A + L) * dm * (X + c * v) -
      d * u * θ * (N * X ^ 2 + α * c) ≤ rest)
    (hY : 0 ≤ Y) :
    u * Q * G - u * θ * mixed * G + residual + L * G * c * (u * θ + dm * v) ≤
      (rest + u * θ * ((B + A) * (ef + ε))) * G := by
  let cost := X ^ 2 + (1 + k) * X * Y + |b| * X + |b| * Y + b ^ 2 + c
  have hgap : 0 ≤ cost - c := by dsimp only [cost]; rw [add_sub_cancel_right]; positivity
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hu) hG
  have hp := mul_le_mul_of_nonneg_right hpaid hG
  have nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ u * θ * a * G := by positivity
  have gap := nonneg (L * (cost - c)) (mul_nonneg hL hgap)
  have squares := nonneg (d * (k * b ^ 2 + t * Y ^ 2)) (by positivity)
  have regularizer := nonneg (A * ε) (mul_nonneg hA hε)
  have test : 0 ≤ L * dm * X * G := by positivity
  dsimp only [cost] at gap
  linarith only [hq, hp, hres, gap, squares, regularizer, test]

end RicciFlow.VolumeDichotomy
