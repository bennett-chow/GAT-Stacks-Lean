/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The algebraic and scalar steps in comparing two Ricci flows

Source: Differential Geometry Stacks Project, *Comparing Ricci flows*,
`/threetheorems/foundations/comparing-ricci-flows/` (Kotschwar's energy with all curvature
indices down).

Let `g` and `g̃` be two Riemannian metrics on one slice, `h = g - g̃` the metric difference,
`A = ∇ - ∇̃` the connection difference and `S = Rm_g - Rm_g̃` the difference of the
fully covariant curvature tensors (convention `Rm(X,Y,Z,W) = g(R(X,Y)Z,W)`). The Ricci
tensor is the trace of `Rm` in slots one and four. This file proves, in coordinates on one
tangent space and for real numbers, the finite-dimensional steps that the page uses.

* `inv_sub_inv` (`#ricci-difference-contraction`): for invertible matrices,
  `g⁻¹ - g̃⁻¹ = -(g⁻¹ (g - g̃) g̃⁻¹)`; with `H = g⁻¹ - g̃⁻¹` this is `H = -g⁻¹ h g̃⁻¹`.
* `ric_add_sub_ric` (`#ricci-difference-contraction`): with `ric ginv T a b = ∑ i j, ginv i j
  T i a b j`, `B = Rm_g̃` and `Rm_g = S + B`,
  `ric g⁻¹ (S + B) - ric g̃⁻¹ B = ric g⁻¹ S + ric H B`. This is an identity for arbitrary
  matrices and arrays; no symmetry of `Rm` is used.
* `ric_sub_smul`, `ric_inv_sub_smul`, `ric_homothety` (`#constant-scale`): for `g̃ = c g`
  with `c ≠ 0` and `Rm_g̃ = c Rm`, the two terms are `(1 - c) Ric` and `(c - 1) Ric`, and
  their sum is `0`. `ric_sub_smul_ne_zero` records that the first term alone is nonzero when
  `c ≠ 1` and `Ric_ab ≠ 0`, so the inverse-metric difference cannot be omitted.
* `sum_le_sqrt_three_mul`, `sum_mul_le_sqrt_three_mul`, `abs_inner_le_sqrt_three_mul`
  (`#proof-curvature-remainder-cost-only-energy-density`): with `e = h² + A² + S²` and
  `D = h + A + S`, for all real `h, A, S` we have `D ≤ √(3e)` and `D S ≤ √3 e`; and in a real
  inner product space, `‖F‖ ≤ C (h + A + ‖S‖)` with `C ≥ 0` gives
  `|⟪F, S⟫| ≤ C √3 (h² + A² + ‖S‖²)`.
* `add_sq_le_two_mul`, `diffusion_absorption` (`#diffusion-absorption`): for all reals,
  `(h + A)² ≤ 2(h² + A²)` and `-2x² + C(h + A)x ≤ -x² + C²(h² + A²)/2`.
* `antitoneOn_exp_mul`, `eq_zero_of_deriv_le_mul` (`#proof-zero-energy-starting-time-suffice`):
  if `E` is continuous on `[a, c]`, differentiable on `(a, c)` and `E' ≤ K E` there, then
  `t ↦ exp(-K (t - a)) E(t)` is antitone on `[a, c]`; if moreover `E ≥ 0` on `[a, c]` and
  `E(a) = 0`, then `E = 0` on `[a, c]`.

Not proved here: the evolution equations of `h`, `A` and `S`, the integrations by parts, the
energy inequality `E' ≤ C E` itself, and forward uniqueness of Ricci flow. These files supply
only the algebra and the one-variable step used in those arguments.
-/

namespace RicciFlow.Analysis.CovariantDifferenceEnergy

/-! ## The inverse-metric difference -/

/-- **Inverse-metric difference.** For invertible real matrices `g` and `g'` (two metrics in
one coordinate frame), `g⁻¹ - g'⁻¹ = -(g⁻¹ (g - g') g'⁻¹)`. With `h = g - g'` and
`H = g⁻¹ - g'⁻¹` this is the identity `H = -g⁻¹ h g'⁻¹` of the page, which gives `|H| ≤ C|h|`
when both inverses are bounded. Invertibility of `g` is used for `g⁻¹ g = 1` and invertibility
of `g'` for `g' g'⁻¹ = 1`. -/
theorem inv_sub_inv {n : ℕ} (g g' : Matrix (Fin n) (Fin n) ℝ) (hg : IsUnit g.det)
    (hg' : IsUnit g'.det) : g⁻¹ - g'⁻¹ = -(g⁻¹ * (g - g') * g'⁻¹) := by
  rw [mul_sub, sub_mul, Matrix.nonsing_inv_mul _ hg, one_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ hg', mul_one, neg_sub]

/-! ## Ricci contraction with two inverse metrics -/

/-- The **Ricci contraction** of a four-index array `T` (all indices down, `T i a b j` in the
slot order `Rm(∂_i, ∂_a, ∂_b, ∂_j)`) against an inverse metric `ginv`: the trace in slots one
and four, `ric ginv T a b = ∑ i, ∑ j, ginv i j * T i a b j`. With the convention
`Rm(X,Y,Z,W) = g(R(X,Y)Z,W)` and `ginv = g⁻¹`, `ric g⁻¹ Rm_g` is the Ricci tensor `R_ab`. -/
def ric {n : ℕ} (ginv : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a b : Fin n) : ℝ :=
  ∑ i, ∑ j, ginv i j * T i a b j

/-- **Ricci-difference contraction.** For any two inverse metrics `ginv`, `ginv'` and arrays
`S`, `B`: `ric ginv (S + B) - ric ginv' B = ric ginv S + ric (ginv - ginv') B`. With
`ginv = g⁻¹`, `ginv' = g̃⁻¹`, `B = Rm_g̃` and `S = Rm_g - Rm_g̃` this is the page's
`R_ab - R̃_ab = g^{ij} S_{iabj} + H^{ij} B_{iabj}` with `H = g⁻¹ - g̃⁻¹`. No hypothesis is
needed: the identity is bilinearity of the contraction. -/
theorem ric_add_sub_ric {n : ℕ} (ginv ginv' : Matrix (Fin n) (Fin n) ℝ)
    (S B : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) :
    ric ginv (S + B) a b - ric ginv' B a b = ric ginv S a b + ric (ginv - ginv') B a b := by
  unfold ric
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Matrix.sub_apply]
  ring

/-- **Homothety check, curvature term.** For any real `c`,
`ric ginv (Rm - c • Rm) = (1 - c) ric ginv Rm`. On homothetic metrics `g̃ = c g` one has
`Rm_g̃ = c Rm_g` (last index lowered by `g̃`), so with `ginv = g⁻¹` this is the page's
`g⁻¹ · (Rm - c Rm) = (1 - c) Ric`. -/
theorem ric_sub_smul {n : ℕ} (ginv : Matrix (Fin n) (Fin n) ℝ)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) (c : ℝ) (a b : Fin n) :
    ric ginv (Rm - c • Rm) a b = (1 - c) * ric ginv Rm a b := by
  unfold ric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Homothety check, inverse-metric term.** For `c ≠ 0`,
`ric (ginv - c⁻¹ • ginv) (c • Rm) = (c - 1) ric ginv Rm`. With `ginv = g⁻¹` and
`g̃⁻¹ = c⁻¹ g⁻¹` this is the page's `(g⁻¹ - c⁻¹ g⁻¹) · (c Rm) = (c - 1) Ric`. The hypothesis
`c ≠ 0` is used for `c⁻¹ c = 1`; for `c = 0` the left side is `0`. -/
theorem ric_inv_sub_smul {n : ℕ} (ginv : Matrix (Fin n) (Fin n) ℝ)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (a b : Fin n) :
    ric (ginv - c⁻¹ • ginv) (c • Rm) a b = (c - 1) * ric ginv Rm a b := by
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  unfold ric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(ginv i j * Rm i a b j)) * hcc

/-- **Homothety check.** For an invertible matrix `g`, a constant `c ≠ 0` and `g̃ = c • g`
with `Rm_g̃ = c • Rm`, the two terms of the Ricci-difference contraction cancel:
`ric g⁻¹ (Rm - c • Rm) + ric (g⁻¹ - (c • g)⁻¹) (c • Rm) = 0`, as it must because covariant
Ricci depends only on the connection, which is the same for `g` and `c g`. Invertibility of
`g` and `c ≠ 0` give `(c • g)⁻¹ = c⁻¹ • g⁻¹`. -/
theorem ric_homothety {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (hg : IsUnit g.det)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (a b : Fin n) :
    ric g⁻¹ (Rm - c • Rm) a b + ric (g⁻¹ - (c • g)⁻¹) (c • Rm) a b = 0 := by
  have hinv : (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
    have h := Matrix.inv_smul' g (Units.mk0 c hc) hg
    rwa [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at h
  rw [hinv, ric_sub_smul, ric_inv_sub_smul _ _ hc]
  ring

/-- **Omitting the inverse-metric difference fails.** If `c ≠ 1` and `ric ginv Rm a b ≠ 0`,
then the curvature term `ric ginv (Rm - c • Rm) a b` alone is nonzero (it equals
`(1 - c) ric ginv Rm a b`). For two round spheres `g̃ = c g` this term is `(1 - c) Ric ≠ 0`
although the covariant Ricci tensors agree. -/
theorem ric_sub_smul_ne_zero {n : ℕ} (ginv : Matrix (Fin n) (Fin n) ℝ)
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) {c : ℝ} {a b : Fin n} (hc : c ≠ 1)
    (hR : ric ginv Rm a b ≠ 0) : ric ginv (Rm - c • Rm) a b ≠ 0 := by
  rw [ric_sub_smul]
  exact mul_ne_zero (sub_ne_zero.mpr hc.symm) hR

/-! ## Pointwise energy-density inequalities -/

/-- **`D ≤ √(3e)`.** For all reals `h, A, S` (in use, the norms `|h|, |A|, |S|`),
`h + A + S ≤ √(3 (h² + A² + S²))`. This is Cauchy–Schwarz in `ℝ³`:
`(h + A + S)² ≤ 3 (h² + A² + S²)`, with equality when `h = A = S ≥ 0`. -/
theorem sum_le_sqrt_three_mul (h A S : ℝ) : h + A + S ≤ √(3 * (h ^ 2 + A ^ 2 + S ^ 2)) :=
  (le_abs_self _).trans
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg (h - A), sq_nonneg (A - S), sq_nonneg (h - S)]))

/-- **`D |S| ≤ √3 e`.** For all reals `h, A, S`,
`(h + A + S) S ≤ √3 (h² + A² + S²)`. Proof: `|h + A + S| ≤ √(3e)` and `|S| ≤ √e` with
`e = h² + A² + S²`, and `√(3e) √e = √3 e`. -/
theorem sum_mul_le_sqrt_three_mul (h A S : ℝ) :
    (h + A + S) * S ≤ √3 * (h ^ 2 + A ^ 2 + S ^ 2) := by
  have he : 0 ≤ h ^ 2 + A ^ 2 + S ^ 2 := by positivity
  have hD : (h + A + S) ^ 2 ≤ 3 * (h ^ 2 + A ^ 2 + S ^ 2) := by
    nlinarith [sq_nonneg (h - A), sq_nonneg (A - S), sq_nonneg (h - S)]
  have hS : S ^ 2 ≤ h ^ 2 + A ^ 2 + S ^ 2 := by nlinarith [sq_nonneg h, sq_nonneg A]
  calc (h + A + S) * S ≤ |(h + A + S) * S| := le_abs_self _
    _ = |h + A + S| * |S| := abs_mul _ _
    _ ≤ √(3 * (h ^ 2 + A ^ 2 + S ^ 2)) * √(h ^ 2 + A ^ 2 + S ^ 2) :=
        mul_le_mul (Real.abs_le_sqrt hD) (Real.abs_le_sqrt hS) (abs_nonneg _)
          (Real.sqrt_nonneg _)
    _ = √3 * (h ^ 2 + A ^ 2 + S ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt he]

/-- **The curvature remainder costs only the energy density.** In a real inner product
space `V` (one fibre of the curvature bundle), if `‖F‖ ≤ C (h + A + ‖S‖)` with `C ≥ 0`, then
`|⟪F, S⟫| ≤ C √3 (h² + A² + ‖S‖²)`. Here `h`, `A` stand for `|h|`, `|A|`. The proof is
Cauchy–Schwarz `|⟪F, S⟫| ≤ ‖F‖ ‖S‖`, the bound on `‖F‖` (multiplied by `‖S‖ ≥ 0`), and
`sum_mul_le_sqrt_three_mul` (multiplied by `C ≥ 0`). -/
theorem abs_inner_le_sqrt_three_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F S : V) {h A C : ℝ} (hC : 0 ≤ C) (hF : ‖F‖ ≤ C * (h + A + ‖S‖)) :
    |inner ℝ F S| ≤ C * √3 * (h ^ 2 + A ^ 2 + ‖S‖ ^ 2) :=
  calc |inner ℝ F S| ≤ ‖F‖ * ‖S‖ := abs_real_inner_le_norm F S
    _ ≤ C * (h + A + ‖S‖) * ‖S‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg S)
    _ = C * ((h + A + ‖S‖) * ‖S‖) := mul_assoc _ _ _
    _ ≤ C * (√3 * (h ^ 2 + A ^ 2 + ‖S‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_three_mul h A ‖S‖) hC
    _ = C * √3 * (h ^ 2 + A ^ 2 + ‖S‖ ^ 2) := (mul_assoc _ _ _).symm

/-! ## Absorbing the derivative of curvature -/

/-- **`(|h| + |A|)² ≤ 2(|h|² + |A|²)`**, for all reals `h, A`; the difference is
`(h - A)²`. -/
theorem add_sq_le_two_mul (h A : ℝ) : (h + A) ^ 2 ≤ 2 * (h ^ 2 + A ^ 2) := by
  nlinarith [sq_nonneg (h - A)]

/-- **Diffusion absorption.** For all reals `x, h, A, C` (in use `x = |∇S|`, `h = |h|`,
`A = |A|`), `-2x² + C (h + A) x ≤ -x² + C² (h² + A²) / 2`. The page applies `2xy ≤ x² + y²`
with `y = (C/2)(h + A)` and then `(h + A)² ≤ 2(h² + A²)`. Exactly: the right side minus the
left side equals `(2x - C(h + A))²/4 + C²(h - A)²/4 ≥ 0`. -/
theorem diffusion_absorption (x h A C : ℝ) :
    -2 * x ^ 2 + C * (h + A) * x ≤ -x ^ 2 + C ^ 2 * (h ^ 2 + A ^ 2) / 2 := by
  nlinarith [sq_nonneg (2 * x - C * (h + A)), sq_nonneg (C * (h - A))]

/-! ## The integrating factor -/

/-- **Integrating factor.** Let `E` be continuous on `[a, c]` and differentiable on `(a, c)`
with `E' ≤ K E` on `(a, c)` (any real `K`). Then `t ↦ exp(-K (t - a)) E(t)` is antitone on
`[a, c]`: on `(a, c)` its derivative is `exp(-K (t - a)) (E'(t) - K E(t)) ≤ 0`, and the
mean value theorem (`antitoneOn_of_deriv_nonpos` on the convex set `[a, c]`, whose interior
is `(a, c)`) gives monotonicity. -/
theorem antitoneOn_exp_mul {E : ℝ → ℝ} {a c K : ℝ} (hE : ContinuousOn E (Set.Icc a c))
    (hd : DifferentiableOn ℝ E (Set.Ioo a c)) (hK : ∀ t ∈ Set.Ioo a c, deriv E t ≤ K * E t) :
    AntitoneOn (fun t => Real.exp (-K * (t - a)) * E t) (Set.Icc a c) := by
  have hder : ∀ x ∈ Set.Ioo a c, HasDerivAt (fun t => Real.exp (-K * (t - a)) * E t)
      (Real.exp (-K * (x - a)) * -K * E x + Real.exp (-K * (x - a)) * deriv E x) x := by
    intro x hx
    have h0 : HasDerivAt (fun t => -K * (t - a)) (-K) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-K)
    have hEx : DifferentiableAt ℝ E x := hd.differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    exact h0.exp.mul hEx.hasDerivAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc a c) ?_ ?_ ?_
  · exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) hE
  · rw [interior_Icc]
    exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hder x hx).deriv]
    have hpos := Real.exp_pos (-K * (x - a))
    have hx' := hK x hx
    calc Real.exp (-K * (x - a)) * -K * E x + Real.exp (-K * (x - a)) * deriv E x
        = Real.exp (-K * (x - a)) * (deriv E x - K * E x) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

/-- **Zero initial energy persists.** Let `E` be continuous on `[a, c]`, differentiable on
`(a, c)`, nonnegative on `[a, c]`, with `E' ≤ K E` on `(a, c)` and `E(a) = 0`. Then `E = 0`
on `[a, c]`. Proof: by `antitoneOn_exp_mul`, `0 ≤ exp(-K (t - a)) E(t) ≤ exp(0) E(a) = 0`.
The hypothesis `E ≥ 0` gives the lower bound and `E(a) = 0` the upper bound. Both are
needed: `E = (t - a)²` fails `E' ≤ K E` near `a`, and `E = exp(K (t - a))` has `E(a) = 1`. -/
theorem eq_zero_of_deriv_le_mul {E : ℝ → ℝ} {a c K : ℝ} (hE : ContinuousOn E (Set.Icc a c))
    (hd : DifferentiableOn ℝ E (Set.Ioo a c)) (h0 : ∀ t ∈ Set.Icc a c, 0 ≤ E t)
    (hK : ∀ t ∈ Set.Ioo a c, deriv E t ≤ K * E t) (ha : E a = 0) :
    ∀ t ∈ Set.Icc a c, E t = 0 := by
  intro t ht
  have hac : a ≤ c := ht.1.trans ht.2
  have hle : Real.exp (-K * (t - a)) * E t ≤ Real.exp (-K * (a - a)) * E a :=
    antitoneOn_exp_mul hE hd hK (Set.left_mem_Icc.mpr hac) ht ht.1
  rw [ha, mul_zero] at hle
  have hpos := Real.exp_pos (-K * (t - a))
  have ht0 := h0 t ht
  exact le_antisymm (by nlinarith) ht0

end RicciFlow.Analysis.CovariantDifferenceEnergy
