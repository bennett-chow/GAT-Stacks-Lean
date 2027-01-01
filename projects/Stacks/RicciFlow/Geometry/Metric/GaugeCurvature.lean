/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Change of frame for the curvature of a matrix-valued connection form

Source: DG Stacks, Foundations, *Connections in frames*, frame-change formula
(`/threetheorems/foundations/connections-in-frames/#frame-change-formula`).

Let `U ⊆ ℝⁿ` be open. A connection on the trivial bundle `U × ℝᵏ` is `∇ = d + A`, where the
connection form `A = Σᵢ Aᵢ dxⁱ` has matrix coefficients `Aᵢ : U → Mₖ(ℝ)`; on an `ℝᵏ`-valued
function `s` it acts by `∇ᵢ s = ∂ᵢ s + Aᵢ s`. Its curvature `F = dA + A ∧ A` has components

  `F_ij = ∂ᵢ A_j − ∂ⱼ A_i + A_i A_j − A_j A_i`,

so that `∇ᵢ∇ⱼ s − ∇ⱼ∇ᵢ s = F_ij s`. If `g : U → GLₖ(ℝ)` changes the frame, `s = g s'`, then
`∇ᵢ s = g (∂ᵢ s' + A'ᵢ s')` with the gauge-transformed form

  `A'ᵢ = g⁻¹ Aᵢ g + g⁻¹ ∂ᵢ g`.

**Theorem** (`curvature_gaugeTransform`). If each `Aᵢ` is `C¹` and `g` is `C²` and invertible on
`U`, then `F'_ij = g⁻¹ F_ij g` on `U`.

Proof by hand. Write `h = g⁻¹`, so `∂ᵢ h = −h (∂ᵢ g) h`. Then
`∂ᵢ A'_j = −h gᵢ h A_j g + h (∂ᵢ A_j) g + h A_j gᵢ − h gᵢ h g_j + h g_ij` and
`A'_i A'_j = h A_i A_j g + h A_i g_j + h gᵢ h A_j g + h gᵢ h g_j`, using `g h = 1`.
In the sum the terms with `gᵢ h` cancel. The terms `h A_j gᵢ + h A_i g_j` and
`h g_ij` are symmetric in `i, j` (the latter by symmetry of second derivatives, which is
where `C²` is used), so they cancel in `F'_ij`, leaving `h F_ij g`.

The derivative of `g⁻¹` comes from Mathlib's `hasFDerivAt_ringInverse` in the complete normed
algebra of matrices; derivatives of matrix-valued maps use the `L∞` operator norm
(`Matrix.Norms.Operator`), and `fderiv` does not depend on this choice of norm.

The same law holds at the level of linear operators in Ziyang Qin's `DifferentialGeometry`
library, as `connectionFormCurvatureCLM_intertwines_of_parallel` (a parallel bundle map
intertwines curvatures); this file gives the matrix and coordinate form used on the page.
-/

open scoped Matrix.Norms.Operator

namespace RicciFlow.Geometry.GaugeCurvature

/-- The partial derivative `∂ᵢ f (x) = Df(x) eᵢ` of a matrix-valued function on `ℝⁿ`, where
`eᵢ = Pi.single i 1` is the `i`-th standard basis vector. -/
noncomputable def partialDeriv {n k : ℕ} (i : Fin n)
    (f : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The curvature components `F_ij = ∂ᵢ A_j − ∂ⱼ A_i + A_i A_j − A_j A_i` of the connection
`∇ = d + A` with matrix coefficients `A_i`; the sign is fixed by `∇ᵢ∇ⱼ − ∇ⱼ∇ᵢ = F_ij`. -/
noncomputable def curvature {n k : ℕ} (A : Fin n → (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : Matrix (Fin k) (Fin k) ℝ :=
  partialDeriv i (A j) x - partialDeriv j (A i) x + A i x * A j x - A j x * A i x

/-- The gauge-transformed connection form `A'ᵢ = g⁻¹ Aᵢ g + g⁻¹ ∂ᵢ g`, the form of `∇` in
the frame changed by `g`, i.e. `∇ᵢ (g s) = g (∂ᵢ s + A'ᵢ s)`. Here `g⁻¹` is the matrix
inverse, which is the true inverse wherever `det g ≠ 0`. -/
noncomputable def gaugeTransform {n k : ℕ} (g : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (A : Fin n → (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (g x)⁻¹ * A i x * g x + (g x)⁻¹ * partialDeriv i g x

/-- **Frame-change formula for curvature.** If `U` is open, every `Aᵢ` is `C¹` on `U` and `g`
is `C²` with invertible values on `U`, then `F'_ij = g⁻¹ F_ij g` at every point of `U`.
Openness and `C¹` give differentiability of `Aᵢ` at `x`; `C²` gives differentiability of
`∂g` and the symmetry `∂ᵢ∂ⱼ g = ∂ⱼ∂ᵢ g`; invertibility gives `∂ᵢ g⁻¹ = −g⁻¹ (∂ᵢ g) g⁻¹`. -/
theorem curvature_gaugeTransform {n k : ℕ} {U : Set (Fin n → ℝ)} (_hU : IsOpen U)
    {A : Fin n → (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin k) (Fin k) ℝ}
    (_hA : ∀ i, ContDiffOn ℝ 1 (A i) U) (_hg : ContDiffOn ℝ 2 g U)
    (_hdet : ∀ x ∈ U, IsUnit (g x).det) {x : Fin n → ℝ} (_hx : x ∈ U) (i j : Fin n) :
    curvature (gaugeTransform g A) x i j = (g x)⁻¹ * curvature A x i j * g x := by
  have hU : U ∈ nhds x := _hU.mem_nhds _hx
  have hgx : ContDiffAt ℝ 2 g x := _hg.contDiffAt hU
  have hAd : ∀ l, DifferentiableAt ℝ (A l) x := fun l =>
    ((_hA l).contDiffAt hU).differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hgx.differentiableAt (by norm_num)
  have hdgd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hgx.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hgx.isSymmSndFDerivAt (by simp)
  obtain ⟨u, hu⟩ : IsUnit (g x) := (Matrix.isUnit_iff_isUnit_det _).2 (_hdet x _hx)
  set h : Matrix (Fin k) (Fin k) ℝ := ((u⁻¹ : (Matrix (Fin k) (Fin k) ℝ)ˣ) :
    Matrix (Fin k) (Fin k) ℝ) with hh
  have hinv : ∀ y, (g y)⁻¹ = Ring.inverse (g y) := fun y => Matrix.nonsing_inv_eq_ringInverse _
  have hInvG : Ring.inverse (g x) = h := by rw [← hu, Ring.inverse_unit]
  have hInvD : HasFDerivAt (fun y => Ring.inverse (g y))
      ((-ContinuousLinearMap.mulLeftRight ℝ _ h h).comp
        (fderiv ℝ g x)) x := by
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at this
    exact this.comp x hgd.hasFDerivAt
  have hDg : ∀ l, HasFDerivAt (fun y => partialDeriv l g y)
      ((fderiv ℝ (fderiv ℝ g) x).flip (Pi.single l 1)) x := by
    intro l
    have := hdgd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single l (1 : ℝ)) x)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply]
    exact (congrArg (· + _) (map_zero (fderiv ℝ g x))).trans (zero_add _)
  have hD : ∀ a b, partialDeriv a (gaugeTransform g A b) x =
      -(h * partialDeriv a g x * h) * A b x * g x + h * partialDeriv a (A b) x * g x
        + h * A b x * partialDeriv a g x
        + -(h * partialDeriv a g x * h) * partialDeriv b g x
        + h * fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have hfun : gaugeTransform g A b = (fun y => Ring.inverse (g y)) * A b * g
        + (fun y => Ring.inverse (g y)) * (fun y => partialDeriv b g y) := by
      funext y; simp [gaugeTransform, hinv]
    have hH := ((hInvD.mul' (hAd b).hasFDerivAt).mul' hgd.hasFDerivAt).add
      (hInvD.mul' (hDg b))
    rw [partialDeriv, hfun]
    refine (congrArg (· (Pi.single a 1)) hH.fderiv).trans ?_
    have hsm : ∀ (c : Matrix (Fin k) (Fin k) ℝ)
        (L : (Fin n → ℝ) →L[ℝ] Matrix (Fin k) (Fin k) ℝ) v, (c • L) v = c * L v :=
      fun _ _ _ => rfl
    have hfl : ∀ v w, ((fderiv ℝ (fderiv ℝ g) x).flip w) v = fderiv ℝ (fderiv ℝ g) x v w :=
      fun _ _ => rfl
    simp only [Pi.mul_apply, ContinuousLinearMap.neg_comp, smul_neg, smul_add, add_apply,
      smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul,
      neg_mul, hInvG, hfl]
    erw [hsm, hsm]
    simp only [mul_assoc]
    ac_rfl
  have hgt : ∀ l, gaugeTransform g A l x = h * A l x * g x + h * partialDeriv l g x := by
    intro l; simp [gaugeTransform, hinv, hInvG]
  have hGh : ∀ X : Matrix (Fin k) (Fin k) ℝ, g x * (h * X) = X := by
    intro X; rw [hh, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have hRHS : (g x)⁻¹ = h := by rw [hinv, hInvG]
  have hs : fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1) := hsymm _ _
  unfold curvature
  rw [hD i j, hD j i, hgt i, hgt j, hs, hRHS]
  simp only [mul_add, add_mul, sub_eq_add_neg, neg_mul, mul_neg, neg_add, mul_assoc, hGh]
  abel

end RicciFlow.Geometry.GaugeCurvature
