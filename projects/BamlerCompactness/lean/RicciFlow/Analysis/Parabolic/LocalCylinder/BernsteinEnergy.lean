/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.GradientEnergyIdentity
import RicciFlow.Analysis.Parabolic.LocalCylinder.GradientEnergyAlgebra
import RicciFlow.Analysis.Parabolic.LocalCylinder.SquareEnergy

/-! # Both coordinate Bernstein differential inequalities with one explicit constant -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- One common numerical coefficient for the two scalar Bernstein energies. -/
def bernsteinEnergyCoefficient (n : ℕ) (ell K : ℝ) : ℝ :=
  1 + (n : ℝ) ^ 2 * K ^ 2 / ell + 4 * K + K ^ 2

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The two actual Bernstein energy inequalities follow from the same scalar
equation and first spatial coefficient bounds. The constant is numerical and
shared; signed solutions and the available top-time endpoint are included. -/
theorem bernstein_pointwise_energy_inequalities
    {a b t : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (potential : ℝ → E → ℝ) (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U)
    {ell K : ℝ} (hell : 0 < ell) (hK : 0 ≤ K)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A t y i j) x)
    (hB : DifferentiableAt ℝ (drift t) x)
    (hpotential : DifferentiableAt ℝ (potential t) x)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j)
    (hDA : ∀ i j, ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ K)
    (hDB : ‖fderiv ℝ (drift t) x‖ ≤ K)
    (hDc : ‖fderiv ℝ (potential t) x‖ ≤ K) (hc : potential t x ≤ K)
    (heq : ∀ y ∈ U, cylinderOperator a b e A drift u t y = potential t y * u t y) :
    let C := bernsteinEnergyCoefficient (Fintype.card ι) ell K
    1 ≤ C ∧
      cylinderOperator a b e A drift (fun s y => u s y ^ 2) t x ≤
        -2 * ell * ‖fderiv ℝ (u t) x‖ ^ 2 + C * u t x ^ 2 ∧
      cylinderOperator a b e A drift (fun s y => ‖fderiv ℝ (u s) y‖ ^ 2) t x ≤
        -ell * (∑ i, ∑ j, fderiv ℝ (fderiv ℝ (u t)) x (e i) (e j) ^ 2) +
          C * (‖fderiv ℝ (u t) x‖ ^ 2 + u t x ^ 2) := by
  let C := bernsteinEnergyCoefficient (Fintype.card ι) ell K
  have hterm : 0 ≤ (Fintype.card ι : ℝ) ^ 2 * K ^ 2 / ell := by positivity
  have hC : 1 ≤ C := by dsimp [C, bernsteinEnergyCoefficient]; nlinarith [sq_nonneg K]
  have hCK : 2 * K ≤ C := by dsimp [C, bernsteinEnergyCoefficient]; nlinarith [sq_nonneg K]
  have hslice : ContDiffOn ℝ ∞ (u t) U :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hf : ContDiffAt ℝ 2 (u t) x :=
    (hslice.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have htime : ContDiffOn ℝ ∞ (fun s => u s x) (Icc a b) :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hx⟩)
  have hut := htime.differentiableOn (by simp) t ht
  refine ⟨hC, ?_, ?_⟩
  · have hs := cylinderOperator_sq_le_of_equation a b e A drift u t x ell (potential t x) K
      hut hf helliptic (heq x hx) hc
    have hm := mul_le_mul_of_nonneg_right hCK (sq_nonneg (u t x))
    linarith
  · rw [cylinderOperator_gradient_norm_sq hab hU e A drift potential u hu ht hx
      hA hB hpotential heq]
    have h := coordinate_gradient_energy_algebra e (A t x) (fderiv ℝ (u t) x)
      (fderiv ℝ (fderiv ℝ (u t)) x) (fun i j => fderiv ℝ (fun y => A t y i j) x)
      (fderiv ℝ (drift t) x) (fderiv ℝ (potential t) x) (u t x) (potential t x)
      hell helliptic hDA hDB hDc hc
    have hp := mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (u t x))
    dsimp [C, bernsteinEnergyCoefficient] at hp ⊢
    nlinarith only [h, hp, sq_nonneg ‖fderiv ℝ (u t) x‖]

end RicciFlow.Analysis.Parabolic.LocalCylinder
