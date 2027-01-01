/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The Chern connection in a holomorphic frame: pointwise matrix algebra

Source: Differential Geometry Stacks Project, *The Chern connection and its curvature*,
`complex-geometry/holomorphic-vector-bundles/chern-connection.html` (sections
`#characterization`, `#connection-matrix`, `#connection-gluing`, `#curvature`,
`#flat-line-frame-answer`).

Let `E → M` be a holomorphic vector bundle of rank `r` with a Hermitian metric `h`, conjugate
linear in its first slot. Fix a holomorphic frame `e` and write `H_ab = h(e_a, e_b)` for the
`r × r` Hermitian matrix of the metric, so `Hᴴ = H` and `H` is invertible. A connection has a
matrix `θ` of one-forms, `D(e v) = e (dv + θ v)`. The Chern connection is the one with `θ` of
type `(1,0)` and `dH = θᴴ H + H θ`; the page shows that this forces `θ = H⁻¹ ∂H`.

We work at one point and in one holomorphic coordinate direction `z_k = x + i y`. There a
`(1,0)` form is a matrix times `dz_k`, and we record only its coefficient. We write
`P = ∂H/∂z_k` for the coefficient of `∂H`. Since `H` is Hermitian, `∂H/∂z̄_k = Pᴴ`, so
`dH(∂_x) = P + Pᴴ` and `dH(∂_y) = i P − i Pᴴ` (use `dz(∂_x) = 1`, `dz(∂_y) = i`).
Apart from `hasDerivAt_matrix_inv`, the derivatives are inputs, and the statements are the
matrix identities the page uses.

* `connectionMatrix_eq_iff`: the `(1,0)` part of `dH = θᴴ H + H θ` is `H θ = P`, and this
  determines `θ = H⁻¹ P` (uniqueness).
* `connectionMatrix_metric_compatible`: `θ = H⁻¹ P` satisfies metric compatibility in both
  real directions `∂_x` and `∂_y` (existence).
* `connectionMatrix_overlap`: for a holomorphic change of frame `e' = e A` with `Q = ∂A/∂z_k`,
  `H' = Aᴴ H A` and `∂H' = Aᴴ P A + Aᴴ H Q` (because `∂Aᴴ = 0`), and
  `H'⁻¹ ∂H' = A⁻¹ θ A + A⁻¹ Q`, the gauge rule `θ' = A⁻¹ θ A + A⁻¹ dA`.
* `connectionMatrix_curvature_twoZero`: the `dz_j ∧ dz_k` coefficient of `∂θ + θ ∧ θ`
  vanishes, so the curvature `F = dθ + θ ∧ θ` has no `(2,0)` part.
* `hasDerivAt_matrix_inv`: along a real parameter, `(H⁻¹)' = −H⁻¹ H' H⁻¹` wherever `H` is
  invertible (the derivative of the inverse used for the curvature).
* `flat_line_frame`: for `H = e^{2 Re f}` one has `log H = f + f̄`, and the frame rescaled by
  `e^{-f}` has squared length `1`.

The Lean statements are the displayed matrix and scalar identities. The formulas for `H'` and
`∂H'`, the bundle-level meaning of the coefficients, and the passage to differential forms are
taken from the page and are not proved here.
-/

open Matrix

namespace RicciFlow.Complex.ChernConnectionFrame

/-- **Uniqueness of the Chern connection matrix.** Let `H` be the (invertible) metric matrix in a
holomorphic frame and `P = ∂H/∂z_k` the coefficient of `∂H` in one holomorphic direction. If `θ`
is the `dz_k` coefficient of a type `(1,0)` connection matrix, the `(1,0)` part of metric
compatibility `dH = θᴴ H + H θ` reads `H θ = P` (the term `θᴴ H` has type `(0,1)`). This holds
exactly when `θ = H⁻¹ P`. Invertibility of `H` (`IsUnit H.det`) is used in both directions;
the Hermitian property is not needed here. -/
theorem connectionMatrix_eq_iff {r : ℕ} {H P θ : Matrix (Fin r) (Fin r) ℂ}
    (hH : IsUnit H.det) : H * θ = P ↔ θ = H⁻¹ * P := by
  constructor
  · rintro rfl
    exact (nonsing_inv_mul_cancel_left H θ hH).symm
  · rintro rfl
    exact mul_nonsing_inv_cancel_left H P hH

/-- **Existence: `θ = H⁻¹ ∂H` is metric compatible.** Let `H` be Hermitian (`Hᴴ = H`) and
invertible, and let `P = ∂H/∂z_k`, so that `∂H/∂z̄_k = Pᴴ`. Put `θ = H⁻¹ P`, the `dz_k`
coefficient of `H⁻¹ ∂H`. Evaluating `dH = θᴴ H + H θ` on `∂_x` (where `dz = dz̄ = 1`) gives the
first identity `P + Pᴴ = θᴴ H + H θ`; on `∂_y` (where `dz = i`, `dz̄ = -i`) the `(1,0)` form
`θ dz` takes the value `i θ`, and we get the second identity. The Hermitian hypothesis gives
`(H⁻¹)ᴴ = H⁻¹`, hence `θᴴ H = Pᴴ`; invertibility gives `H θ = P`. -/
theorem connectionMatrix_metric_compatible {r : ℕ} {H P : Matrix (Fin r) (Fin r) ℂ}
    (hHerm : Hᴴ = H) (hH : IsUnit H.det) :
    P + Pᴴ = (H⁻¹ * P)ᴴ * H + H * (H⁻¹ * P) ∧
      Complex.I • P - Complex.I • Pᴴ =
        (Complex.I • (H⁻¹ * P))ᴴ * H + H * (Complex.I • (H⁻¹ * P)) := by
  have hinv : (H⁻¹)ᴴ = H⁻¹ := by rw [conjTranspose_nonsing_inv, hHerm]
  have h1 : (H⁻¹ * P)ᴴ * H = Pᴴ := by
    rw [conjTranspose_mul, hinv, Matrix.mul_assoc, nonsing_inv_mul _ hH, Matrix.mul_one]
  have h2 : H * (H⁻¹ * P) = P := mul_nonsing_inv_cancel_left H P hH
  refine ⟨by rw [h1, h2, add_comm], ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, h1, Matrix.mul_smul, h2,
    show star Complex.I = -Complex.I from Complex.conj_I, neg_smul]
  abel

/-- **The overlap rule.** Change the holomorphic frame by `e' = e A`, with `A` holomorphic and
invertible, and let `Q = ∂A/∂z_k`. The new metric matrix is `H' = Aᴴ H A`. Since the entries
of `Aᴴ` are antiholomorphic, `∂Aᴴ = 0`, so the product rule gives
`∂H'/∂z_k = Aᴴ P A + Aᴴ H Q` with `P = ∂H/∂z_k`. The Chern connection matrix of the new frame,
`H'⁻¹ ∂H'`, then equals `A⁻¹ θ A + A⁻¹ Q` with `θ = H⁻¹ P`: this is the gauge rule
`θ' = A⁻¹ θ A + A⁻¹ dA` (here `dA = ∂A`). Invertibility of `H` and of `A` is used to cancel
`(Aᴴ)⁻¹ Aᴴ` and `H⁻¹ H`; the Hermitian property of `H` is not used. -/
theorem connectionMatrix_overlap {r : ℕ} {H P A Q : Matrix (Fin r) (Fin r) ℂ}
    (hH : IsUnit H.det) (hA : IsUnit A.det) :
    (Aᴴ * H * A)⁻¹ * (Aᴴ * P * A + Aᴴ * H * Q) = A⁻¹ * (H⁻¹ * P) * A + A⁻¹ * Q := by
  have hAH : IsUnit Aᴴ.det := by
    rw [det_conjTranspose]
    exact hA.star
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_add]
  simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hAH,
    nonsing_inv_mul_cancel_left _ _ hH]

/-- **The curvature has no `(2,0)` part.** Take two holomorphic directions `z_j`, `z_k`. Let
`P_j = ∂H/∂z_j`, `P_k = ∂H/∂z_k` and let `P_jk = ∂²H/∂z_j∂z_k`, `P_kj = ∂²H/∂z_k∂z_j`; these
mixed derivatives agree (`P_jk = P_kj`, the only hypothesis used). With `θ_i = H⁻¹ P_i` and
the derivative of the inverse `∂_j H⁻¹ = −H⁻¹ P_j H⁻¹` (an input here; its real-direction
form is `hasDerivAt_matrix_inv`, and the passage to `∂/∂z_j` is not proved here), the product
rule gives `∂_j θ_k = −H⁻¹ P_j H⁻¹ P_k + H⁻¹ P_jk`. The identity says
`∂_j θ_k − ∂_k θ_j = −(θ_j θ_k − θ_k θ_j)`: the `dz_j ∧ dz_k` coefficients of `∂θ` and of
`θ ∧ θ` cancel, so `F = dθ + θ ∧ θ = ∂̄θ` has type `(1,1)`. -/
theorem connectionMatrix_curvature_twoZero {r : ℕ}
    {H Pj Pk Pjk Pkj : Matrix (Fin r) (Fin r) ℂ} (hsymm : Pjk = Pkj) :
    (-(H⁻¹ * Pj * H⁻¹ * Pk) + H⁻¹ * Pjk) - (-(H⁻¹ * Pk * H⁻¹ * Pj) + H⁻¹ * Pkj) =
      -(H⁻¹ * Pj * (H⁻¹ * Pk) - H⁻¹ * Pk * (H⁻¹ * Pj)) := by
  subst hsymm
  simp only [Matrix.mul_assoc]
  abel

/-- **Derivative of the inverse matrix.** Let `H(s)` be a family of complex `r × r` matrices
depending on a real parameter `s`, with derivative `H'` at `s = t`, and suppose `H(t)` is
invertible (`IsUnit (H t).det`). Then `s ↦ H(s)⁻¹` has derivative `−H(t)⁻¹ H' H(t)⁻¹` at `t`;
this is what one gets by differentiating `H⁻¹ H = 1`. Invertibility at `t` is the only
hypothesis beyond differentiability: away from invertible matrices `⁻¹` is Mathlib's junk
value `0`. The proof identifies `⁻¹` with `Ring.inverse` and uses its Fréchet derivative for the
`ℓ^∞`-operator norm on matrices, a local choice of norm that induces the usual topology. -/
theorem hasDerivAt_matrix_inv {r : ℕ} {H : ℝ → Matrix (Fin r) (Fin r) ℂ}
    {H' : Matrix (Fin r) (Fin r) ℂ} {t : ℝ} (hd : HasDerivAt H H' t) (hH : IsUnit (H t).det) :
    HasDerivAt (fun s => (H s)⁻¹) (-((H t)⁻¹ * H' * (H t)⁻¹)) t := by
  let : NormedRing (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedAlgebra
  have hfun : (fun s => (H s)⁻¹) = Ring.inverse ∘ H := by
    funext s
    exact nonsing_inv_eq_ringInverse (H s)
  obtain ⟨u, hu⟩ := ((H t).isUnit_iff_isUnit_det).mpr hH
  have hl : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin r) (Fin r) ℂ) (H t)⁻¹ (H t)⁻¹) (H t) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rwa [coe_units_inv, hu] at h
  have h := hl.comp_hasDerivAt t hd
  rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply] at h
  rw [hfun]
  exact h

/-- **A flat line with a nonzero connection form.** Let `f` be a function on a disk (on the page
it is holomorphic; holomorphy is not used in these two pointwise identities) and let the
holomorphic frame have squared length `H = e^{2 Re f}`. Then `log H = f + f̄` as a complex
number, so `∂ log H = ∂f`. Rescaling the frame by `e^{-f}` multiplies the squared length by
`|e^{-f}|² = e^{-2 Re f}`, and the new frame has squared length `1`. Hence its connection
matrix is zero, matching `A⁻¹ dA = -df` for `A = e^{-f}` (the derivative statements are not
proved here). -/
theorem flat_line_frame (f : ℂ → ℂ) (z : ℂ) :
    ((Real.log (Real.exp (2 * (f z).re)) : ℝ) : ℂ) = f z + star (f z) ∧
      ‖Complex.exp (-f z)‖ ^ 2 * Real.exp (2 * (f z).re) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Real.log_exp, ← starRingEnd_apply, Complex.add_conj]
  · rw [Complex.norm_exp, Complex.neg_re, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring

end RicciFlow.Complex.ChernConnectionFrame
