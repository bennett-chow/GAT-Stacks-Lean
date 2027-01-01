/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The pointwise first Kato inequality

Let `E` be a real normed space, let `F` be a real inner product space, and let
`T : E → F` be differentiable at `x` with `T x ≠ 0`. Write `DT(x) : E → F` for the
derivative of `T` at `x`. Then the length function `y ↦ ‖T y‖` is differentiable at
`x`, and its derivative in the direction `v` is

  `D‖T‖(x) v = ⟪T x, DT(x) v⟫ / ‖T x‖`.

This is the derivative of `‖T‖ = √⟪T, T⟫`. By Cauchy–Schwarz,
`|D‖T‖(x) v| ≤ ‖DT(x) v‖` for every `v`, with equality exactly when `DT(x) v` is a real
multiple of `T x`. Taking the supremum over unit `v` gives the first Kato inequality

  `‖D‖T‖(x)‖ ≤ ‖DT(x)‖`  (operator norms),

and summing squares over an orthonormal basis `e₁, …, eₙ` of `E` gives the
Hilbert–Schmidt form `|∇|T||² = ∑ᵢ (D‖T‖(x) eᵢ)² ≤ ∑ᵢ ‖DT(x) eᵢ‖² = |∇T|²`.

In Riemannian geometry, `T` is a tensor field, `F` is the fibre of the tensor bundle
with the inner product induced by the metric, and `DT(x) v` is replaced by the
covariant derivative `∇_v T`. Since the metric is parallel, `v |T|² = 2⟨T, ∇_v T⟩`,
which is the only property of the derivative used here. So in a parallel orthonormal
frame at a point the geometric statement `|∇|T|| ≤ |∇T|` away from the zeros of `T`
is the statement proved below.

Source: Differential Geometry Stacks Project, foundations queue item `fnd-kato`. The
subject pages on Bochner formulas for harmonic functions and harmonic maps, Shi's
estimates and mean curvature flow use it in this form.

## Lean conventions

`fderiv ℝ f x` is Mathlib's Fréchet derivative. It is `0` when `f` is not
differentiable at `x`. The theorems with the hypothesis `T x ≠ 0` never rely on this
convention: there `‖T‖` is genuinely differentiable. The derivative of `T` is
required to exist, because without it the inequality fails. Take `E = ℝ`, let `F` be the
Euclidean plane, and set `T y = (1 + y, |y|)` near `x = 0`. Then `T 0 = (1, 0) ≠ 0`.
The second coordinate `|y|` has a corner at `0`, so `T` is not differentiable there
and Lean's `fderiv ℝ T 0` is `0`. Yet `‖T y‖ = √(1 + 2y + 2y²)`, whose derivative at
`0` is `1`. So `‖D‖T‖(0)‖ = 1 > 0 = ‖fderiv ℝ T 0‖`.
-/

open scoped RealInnerProductSpace

namespace RicciFlow.Analysis.Kato

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E → F} {x : E}

/-- **Derivative of the length of a vector-valued map.** If `T : E → F` has derivative
`T'` at `x` and `T x ≠ 0`, then `y ↦ ‖T y‖` has derivative
`v ↦ ⟪T x, T' v⟫ / ‖T x‖` at `x`.

The proof writes `‖T y‖ = √(‖T y‖²)`. The square has derivative `2⟪T x, T' v⟫`, and the
hypothesis `T x ≠ 0` is used exactly once: the square root is differentiable at
`‖T x‖² ≠ 0`, with derivative `1 / (2‖T x‖)`. -/
theorem hasFDerivAt_norm_comp {T' : E →L[ℝ] F} (hT : HasFDerivAt T T' x) (h0 : T x ≠ 0) :
    HasFDerivAt (fun y => ‖T y‖) (‖T x‖⁻¹ • (innerSL ℝ (T x)).comp T') x := by
  have hsq : ‖T x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have h := hT.norm_sq.sqrt hsq
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  have hn : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

/-- **Directional derivative of the length.** If `T` is differentiable at `x` and
`T x ≠ 0`, then `D‖T‖(x) v = ⟪T x, DT(x) v⟫ / ‖T x‖`. This is the derivative of
`hasFDerivAt_norm_comp` written as a formula for `fderiv`. -/
theorem fderiv_norm_comp_apply (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0) (v : E) :
    fderiv ℝ (fun y => ‖T y‖) x v = ⟪T x, fderiv ℝ T x v⟫ / ‖T x‖ := by
  rw [(hasFDerivAt_norm_comp hT.hasFDerivAt h0).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Kato's inequality in one direction.** If `T` is differentiable at `x` and
`T x ≠ 0`, then `|D‖T‖(x) v| ≤ ‖DT(x) v‖` for every vector `v`.

This is Cauchy–Schwarz, `|⟪T x, DT(x) v⟫| ≤ ‖T x‖ ‖DT(x) v‖`, divided by `‖T x‖ > 0`. -/
theorem abs_fderiv_norm_comp_apply_le (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0) (v : E) :
    |fderiv ℝ (fun y => ‖T y‖) x v| ≤ ‖fderiv ℝ T x v‖ := by
  have hn : 0 < ‖T x‖ := norm_pos_iff.mpr h0
  rw [fderiv_norm_comp_apply hT h0, abs_div, abs_norm, div_le_iff₀ hn, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- **Equality in Kato's inequality, direction by direction.** If `T` is differentiable
at `x` and `T x ≠ 0`, then `|D‖T‖(x) v| = ‖DT(x) v‖` exactly when `DT(x) v` is a real
multiple of `T x`, that is, when the derivative in the direction `v` only changes the
length of `T` and not its direction.

This is the equality case of Cauchy–Schwarz. The hypothesis `T x ≠ 0` excludes the
alternative `T x = 0` in that equality case. -/
theorem abs_fderiv_norm_comp_apply_eq_iff (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0)
    (v : E) :
    |fderiv ℝ (fun y => ‖T y‖) x v| = ‖fderiv ℝ T x v‖ ↔
      ∃ c : ℝ, fderiv ℝ T x v = c • T x := by
  have hn : 0 < ‖T x‖ := norm_pos_iff.mpr h0
  rw [fderiv_norm_comp_apply hT h0, abs_div, abs_norm, div_eq_iff hn.ne', mul_comm]
  have := (norm_inner_eq_norm_tfae ℝ (T x) (fderiv ℝ T x v)).out 1 3
  rw [Real.norm_eq_abs] at this
  rw [this]
  simp [h0]

/-- **The first Kato inequality.** If `T : E → F` is differentiable at `x` and
`T x ≠ 0`, then the operator norm of the derivative of `‖T‖` at `x` is at most the
operator norm of the derivative of `T`:

  `‖D‖T‖(x)‖ ≤ ‖DT(x)‖`.

For a tensor field `T` this is `|∇|T|| ≤ |∇T|` away from the zeros of `T`. The bound in
each direction is `abs_fderiv_norm_comp_apply_le`, and `‖DT(x) v‖ ≤ ‖DT(x)‖ ‖v‖`. -/
theorem norm_fderiv_norm_comp_le (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0) :
    ‖fderiv ℝ (fun y => ‖T y‖) x‖ ≤ ‖fderiv ℝ T x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    rw [Real.norm_eq_abs]
    exact (abs_fderiv_norm_comp_apply_le hT h0 v).trans (ContinuousLinearMap.le_opNorm _ _)

/-- **The first Kato inequality, including zeros of `T`.** If `T` and `‖T‖` are both
differentiable at `x`, then `‖D‖T‖(x)‖ ≤ ‖DT(x)‖`, whether or not `T x = 0`.

At a zero of `T`, the function `‖T‖ ≥ 0` has a minimum, so its derivative vanishes when
it exists. Away from zeros this is `norm_fderiv_norm_comp_le`. The proof does not use
the differentiability of `‖T‖`: when `‖T‖` is not differentiable, Lean's `fderiv` is
`0` and the inequality holds for a trivial reason. The hypothesis is kept so that the
left side is a genuine derivative. -/
theorem norm_fderiv_norm_comp_le_of_differentiableAt (hT : DifferentiableAt ℝ T x)
    (_hN : DifferentiableAt ℝ (fun y => ‖T y‖) x) :
    ‖fderiv ℝ (fun y => ‖T y‖) x‖ ≤ ‖fderiv ℝ T x‖ := by
  by_cases h0 : T x = 0
  · have hmin : IsLocalMin (fun y => ‖T y‖) x :=
      Filter.Eventually.of_forall fun y => by simp [h0]
    rw [hmin.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _
  · exact norm_fderiv_norm_comp_le hT h0

/-- **The first Kato inequality, Hilbert–Schmidt form.** Let `E` be a finite-dimensional
real inner product space with orthonormal basis `b`. If `T : E → F` is differentiable at
`x` and `T x ≠ 0`, then

  `∑ᵢ (D‖T‖(x) bᵢ)² ≤ ∑ᵢ ‖DT(x) bᵢ‖²`.

The left side is `|∇|T||²` and the right side is the Hilbert–Schmidt norm `|∇T|²`.
The inequality holds term by term by `abs_fderiv_norm_comp_apply_le`; orthonormality of
`b` is only needed to identify the two sums with these norms. -/
theorem sum_sq_fderiv_norm_comp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E → F} {x : E} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (hT : DifferentiableAt ℝ T x) (h0 : T x ≠ 0) :
    ∑ i, (fderiv ℝ (fun y => ‖T y‖) x (b i)) ^ 2 ≤ ∑ i, ‖fderiv ℝ T x (b i)‖ ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_fderiv_norm_comp_apply_le hT h0 (b i)) 2

end RicciFlow.Analysis.Kato
