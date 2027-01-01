/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Area density is at most energy density, pointwise

Let `X` and `Y` be two vectors in a real inner product space. In the Plateau problem they are
the two partial derivatives `X = ∂u/∂x` and `Y = ∂u/∂y` of a map `u` from a planar domain at
one point (DG Stacks, plateau-problem, `#proof`). Put

* the **area density** `J = √(‖X‖² ‖Y‖² − ⟪X, Y⟫²)`, the area of the parallelogram spanned by
  `X` and `Y` (the Gram determinant under the root is nonnegative by Cauchy–Schwarz);
* the **energy density** `e = ½ (‖X‖² + ‖Y‖²)`, with the factor `½` of the Dirichlet energy
  `E(u) = ½ ∫ |∇u|²`.

The algebraic identity

  `e² − J² = ¼ (‖X‖² − ‖Y‖²)² + ⟪X, Y⟫²`

shows `J ≤ e`, with equality exactly when `‖X‖ = ‖Y‖` and `⟪X, Y⟫ = 0`, that is, when the
differential is conformal at that point. Integrating gives `Area(u) ≤ E(u)`, with equality for
conformal maps; that integration is not part of this file.

## Main results

* `energy_sq_sub_area_sq`: the identity above.
* `area_le_energy`: `J ≤ e`.
* `area_eq_energy_iff`: `J = e ↔ ‖X‖ = ‖Y‖ ∧ ⟪X, Y⟫ = 0`.
-/

namespace RicciFlow.MeasureTheory.EnergyArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram determinant `‖X‖² ‖Y‖² − ⟪X, Y⟫²` of two vectors is nonnegative.
This is the Cauchy–Schwarz inequality `|⟪X, Y⟫| ≤ ‖X‖ ‖Y‖`, squared. It is what makes the
square root in the area density `√(‖X‖² ‖Y‖² − ⟪X, Y⟫²)` the root of a nonnegative number. -/
theorem gram_nonneg (X Y : E) : 0 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2 := by
  have h := abs_real_inner_le_norm X Y
  have h2 : |inner ℝ X Y| ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  nlinarith [h2]

/-- The square of the area density `J = √(‖X‖² ‖Y‖² − ⟪X, Y⟫²)` is the Gram determinant.
The root is removed using `gram_nonneg` (Cauchy–Schwarz). -/
theorem area_sq (X Y : E) :
    Real.sqrt (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) ^ 2 =
      ‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2 :=
  Real.sq_sqrt (gram_nonneg X Y)

/-- **Energy minus area, squared.** With the energy density `e = ½ (‖X‖² + ‖Y‖²)` and the area
density `J = √(‖X‖² ‖Y‖² − ⟪X, Y⟫²)`,

  `e² − J² = ¼ (‖X‖² − ‖Y‖²)² + ⟪X, Y⟫²`.

Cauchy–Schwarz (`gram_nonneg`) is used to write `J²` as the Gram determinant; the rest is the
identity `¼ (a + b)² − a b = ¼ (a − b)²` with `a = ‖X‖²`, `b = ‖Y‖²`. -/
theorem energy_sq_sub_area_sq (X Y : E) :
    ((‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2) ^ 2 - Real.sqrt (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) ^ 2 =
      (‖X‖ ^ 2 - ‖Y‖ ^ 2) ^ 2 / 4 + inner ℝ X Y ^ 2 := by
  rw [area_sq]
  ring

/-- **Area density is at most energy density.** For vectors `X`, `Y` in a real inner product space,
`√(‖X‖² ‖Y‖² − ⟪X, Y⟫²) ≤ ½ (‖X‖² + ‖Y‖²)`.
Both sides are nonnegative and, by `energy_sq_sub_area_sq`, `e² − J²` is a sum of squares,
so the Gram determinant `J²` is at most `e²`; take square roots. -/
theorem area_le_energy (X Y : E) :
    Real.sqrt (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) ≤ (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 := by
  have he : 0 ≤ (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 := by positivity
  rw [← Real.sqrt_sq he]
  apply Real.sqrt_le_sqrt
  nlinarith [energy_sq_sub_area_sq X Y, area_sq X Y, sq_nonneg (‖X‖ ^ 2 - ‖Y‖ ^ 2),
    sq_nonneg (inner ℝ X Y)]

/-- **Equality case: conformality.** The area density equals the energy density,
`√(‖X‖² ‖Y‖² − ⟪X, Y⟫²) = ½ (‖X‖² + ‖Y‖²)`, exactly when `‖X‖ = ‖Y‖` and `⟪X, Y⟫ = 0`.
If `J = e`, then `e² − J² = 0`, so both squares in `energy_sq_sub_area_sq` vanish; then
`‖X‖² = ‖Y‖²`, and `‖X‖ = ‖Y‖` because norms are nonnegative. Conversely, if `‖X‖ = ‖Y‖` and
`⟪X, Y⟫ = 0`, the Gram determinant is `(‖Y‖²)²`, whose root is `‖Y‖² = e`. -/
theorem area_eq_energy_iff (X Y : E) :
    Real.sqrt (‖X‖ ^ 2 * ‖Y‖ ^ 2 - inner ℝ X Y ^ 2) = (‖X‖ ^ 2 + ‖Y‖ ^ 2) / 2 ↔
      ‖X‖ = ‖Y‖ ∧ inner ℝ X Y = 0 := by
  have h := energy_sq_sub_area_sq X Y
  constructor
  · intro hJ
    rw [hJ, sub_self] at h
    have h1 : (‖X‖ ^ 2 - ‖Y‖ ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖X‖ ^ 2 - ‖Y‖ ^ 2), sq_nonneg (inner ℝ X Y)]
    have h2 : inner ℝ X Y ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖X‖ ^ 2 - ‖Y‖ ^ 2), sq_nonneg (inner ℝ X Y)]
    refine ⟨?_, pow_eq_zero_iff (two_ne_zero) |>.mp h2⟩
    have h3 : ‖X‖ ^ 2 = ‖Y‖ ^ 2 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
    exact (pow_left_inj₀ (norm_nonneg X) (norm_nonneg Y) two_ne_zero).mp h3
  · rintro ⟨hn, hi⟩
    rw [hn, hi]
    have hsq : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 - (0 : ℝ) ^ 2 = (‖Y‖ ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    ring

end RicciFlow.MeasureTheory.EnergyArea
