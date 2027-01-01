/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.ContractionBounds
import RicciFlow.Analysis.Calculus.QuadraticBallCutoff

/-! # Actual cutoff-energy operator bounds -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A time-independent cutoff has an actual operator bound from its first
and second spatial derivative norms. -/
theorem cylinderOperator_spatial_cutoff_le (a b : ℝ) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E) (χ : E → ℝ)
    (t : ℝ) (x : E) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hA : ∀ i j, |A t x i j| ≤ K) (hB : ‖drift t x‖ ≤ K)
    (hD : ‖fderiv ℝ χ x‖ ≤ 2 / r)
    (hH : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ 2 / r ^ 2) :
    cylinderOperator a b e A drift (fun _ y => χ y) t x ≤
      (2 * (Fintype.card ι : ℝ) ^ 2 * K + 2 * K) / r ^ 2 := by
  have h₁ := abs_coordinate_hessian_contraction_le e (A t x)
    (fderiv ℝ (fderiv ℝ χ) x) hK hA
  have h₂ := (fderiv ℝ χ x).le_opNorm (drift t x)
  have hh := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ (Fintype.card ι : ℝ) ^ 2 * K by positivity)
  have hd := mul_le_mul hD hB (norm_nonneg _) (by positivity : 0 ≤ 2 / r)
  have hdr : 2 / r * K ≤ 2 * K / r ^ 2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    field_simp
    nlinarith [mul_nonneg hK (sub_nonneg.mpr hr1)]
  unfold cylinderOperator
  simp only [derivWithin_fun_const, Pi.zero_apply, zero_sub]
  have he : -(fderiv ℝ χ x (drift t x)) ≤ ‖fderiv ℝ χ x (drift t x)‖ :=
    neg_le_abs _
  have ha := neg_le_abs (∑ i, ∑ j, A t x i j * fderiv ℝ (fderiv ℝ χ) x (e i) (e j))
  calc
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * K * (2 / r ^ 2) + 2 * K / r ^ 2 := by linarith
    _ = _ := by ring

/-- The numerical coefficient caused by the quadratic cutoff and its mixed
energy term. It depends only on dimension, coefficient bounds and ellipticity. -/
def bernsteinCutoffCoefficient (n : ℕ) (ell K : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 2 * K + 4 * K + 128 * (n : ℝ) ^ 4 * K ^ 2 / ell

/-- Actual cutoff multiplication converts the gradient energy inequality
into a radius-scaled upper bound. All derivatives are those of the displayed
functions; no division by their values is used. -/
theorem cylinderOperator_cutoff_gradient_le
    (a b : ℝ) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ) (χ : E → ℝ) (t : ℝ) (x : E)
    {ell K r C : ℝ} (hell : 0 < ell) (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (hC : 0 ≤ C) (hχ : ContDiffAt ℝ 2 χ x)
    (hu : ContDiffAt ℝ 3 (u t) x)
    (hwt : DifferentiableWithinAt ℝ (fun s => ‖fderiv ℝ (u s) x‖ ^ 2) (Icc a b) t)
    (hA : ∀ i j, |A t x i j| ≤ K)
    (hpos : ∀ z : ι → ℝ, 0 ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hB : ‖drift t x‖ ≤ K) (hχ0 : 0 ≤ χ x) (hχ1 : χ x ≤ 1)
    (hD : ‖fderiv ℝ χ x‖ ≤ 2 / r)
    (hH : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ 2 / r ^ 2)
    (henergy : cylinderOperator a b e A drift (fun s y => ‖fderiv ℝ (u s) y‖ ^ 2) t x ≤
      -ell * (∑ i, ∑ j, fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j) ^ 2) +
        C * (‖fderiv ℝ (u t) x‖ ^ 2 + u t x ^ 2)) :
    cylinderOperator a b e A drift (fun s y => χ y ^ 2 * ‖fderiv ℝ (u s) y‖ ^ 2) t x ≤
      (C + bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2) *
        ‖fderiv ℝ (u t) x‖ ^ 2 + C * u t x ^ 2 := by
  let w : ℝ → E → ℝ := fun s y => ‖fderiv ℝ (u s) y‖ ^ 2
  let z : ℝ := ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j) ^ 2
  let N : ℝ := Fintype.card ι
  have hw : 0 ≤ w t x := sq_nonneg _
  have hz : 0 ≤ z := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hwspace : ContDiffAt ℝ 2 (w t) x := by
    have he : w t = fun y => ∑ i, fderiv ℝ (u t) y (e i) ^ 2 := by
      funext y
      exact e.norm_dual _
    rw [he]
    exact ContDiffAt.sum (fun i _ =>
      ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).pow 2)
  have hχsq : ContDiffAt ℝ 2 (fun y => χ y ^ 2) x := hχ.pow 2
  have hid := cylinderOperator_mul a b e A drift (fun _ y => χ y ^ 2) w t x
    (differentiableWithinAt_const _) hwt hχsq hwspace
  have hsq := cylinderOperator_sq a b e A drift (fun _ y => χ y) t x
    (differentiableWithinAt_const _) hχ
  have hdχ : fderiv ℝ (fun y => χ y ^ 2) x = (2 * χ x) • fderiv ℝ χ x := by
    simp only [pow_two]
    rw [fderiv_fun_mul (hχ.differentiableAt (by norm_num))
      (hχ.differentiableAt (by norm_num))]
    module
  rw [hsq] at hid
  simp only [hdχ, _root_.smul_apply, smul_eq_mul] at hid
  have hcross : |∑ i, ∑ j, A t x i j *
      (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
        fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j)))| ≤
      (8 * N ^ 2 * K / r) * χ x * ‖fderiv ℝ (w t) x‖ := by
    have h₁ := abs_coordinate_dual_contraction_le e (A t x)
      (fderiv ℝ χ x) (fderiv ℝ (w t) x) hK hA
    have h₂ := abs_coordinate_dual_contraction_le e (A t x)
      (fderiv ℝ (w t) x) (fderiv ℝ χ x) hK hA
    have he : (∑ i, ∑ j, A t x i j *
        (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
          fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j)))) =
        2 * χ x * ((∑ i, ∑ j, A t x i j * fderiv ℝ χ x (e i) *
          fderiv ℝ (w t) x (e j)) +
          ∑ i, ∑ j, A t x i j * fderiv ℝ (w t) x (e i) * fderiv ℝ χ x (e j)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * χ x)]
    calc
      _ ≤ 2 * χ x * (N ^ 2 * K * ‖fderiv ℝ χ x‖ * ‖fderiv ℝ (w t) x‖ +
          N ^ 2 * K * ‖fderiv ℝ (w t) x‖ * ‖fderiv ℝ χ x‖) := by
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
          (by positivity)
      _ ≤ 2 * χ x * (N ^ 2 * K * (2 / r) * ‖fderiv ℝ (w t) x‖ +
          N ^ 2 * K * ‖fderiv ℝ (w t) x‖ * (2 / r)) := by gcongr
      _ = _ := by ring
  have hgrad := norm_fderiv_gradient_norm_sq_sq_le e (hu.of_le (by norm_num))
  have hy := cutoff_cross_young hell (show 0 ≤ 8 * N ^ 2 * K / r by positivity)
    hχ0 hw hz hgrad
  have hcut := cylinderOperator_spatial_cutoff_le a b e A drift χ t x hK hr hr1 hA hB hD hH
  have hpositive := hpos (fun i => fderiv ℝ χ x (e i))
  have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith
  have hen := mul_le_mul_of_nonneg_left henergy (sq_nonneg (χ x))
  have hcut' := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 * χ x * w t x by positivity)
  have hlow := mul_nonneg (mul_nonneg (sq_nonneg (χ x)) hell.le) hz
  have hcs := mul_le_mul_of_nonneg_right hχ2 (mul_nonneg hC (add_nonneg hw (sq_nonneg (u t x))))
  have hc1 := mul_le_mul_of_nonneg_right hχ1
    (show 0 ≤ 2 * w t x * ((2 * N ^ 2 * K + 2 * K) / r ^ 2) by positivity)
  have hp := mul_nonneg hw hpositive
  have hcross' := neg_le_abs (∑ i, ∑ j, A t x i j *
      (2 * χ x * fderiv ℝ χ x (e i) * fderiv ℝ (w t) x (e j) +
        fderiv ℝ (w t) x (e i) * (2 * χ x * fderiv ℝ χ x (e j))))
  rw [hid]
  change _ ≤ (C + bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2) * w t x + _
  have hnum : 2 * ((8 * N ^ 2 * K / r) ^ 2) / ell +
      2 * ((2 * N ^ 2 * K + 2 * K) / r ^ 2) =
      bernsteinCutoffCoefficient (Fintype.card ι) ell K / r ^ 2 := by
    dsimp [bernsteinCutoffCoefficient, N]
    field_simp
    ring
  dsimp only [w, z, N] at hen hy hcut' hcs hc1 hp hlow ⊢
  dsimp only [N] at hnum hcross
  nlinarith only [hen, hy, hcut', hcs, hc1, hp, hlow, hcross', hcross, hnum]

end RicciFlow.Analysis.Parabolic.LocalCylinder
