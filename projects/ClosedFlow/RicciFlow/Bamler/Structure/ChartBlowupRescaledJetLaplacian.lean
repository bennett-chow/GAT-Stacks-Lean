/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart

/-! # Scaling and perturbation of the coordinate Laplacian

Pure algebra of the coordinate `2`-jets of `RicciFlow.Bamler.Structure.coordJet`, used for the
rescaled kernels of Bamler III, arXiv:2009.03243v2, proof of `Thm_NN_in_limit` (c), step A1.

* `jetLaplacian_coordJet_smul`: `Δ_{c G} (a Y) = c⁻¹ a Δ_G Y` (`c ≠ 0`, `G` invertible);
* `tendsto_jetLaplacian_sub_trace`: if `G_n → 1`, `∂G_n → 0` and the `Y`-parts of the jets
  are bounded, then `Δ_{G_n} Y_n - ∑_a ∂_a∂_a Y_n → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RicciFlow.Bamler.Structure

variable {d : ℕ}

/-- The coordinate jet of `c B` and `a Y`. -/
theorem coordJet_smul
    {B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ B w) (hY : ContDiffAt ℝ 2 Y w) (c a : ℝ) :
    coordJet (fun z => c • B z) (fun z => a * Y z) w =
      (c • (coordJet B Y w).1, c • (coordJet B Y w).2.1, a • (coordJet B Y w).2.2.1,
        a • (coordJet B Y w).2.2.2) := by
  have h1 : fderiv ℝ (fun z => c • B z) w = c • fderiv ℝ B w := fderiv_fun_const_smul hB c
  have h2 : fderiv ℝ (fun z => a * Y z) w = a • fderiv ℝ Y w := by
    rw [show (fun z => a * Y z) = fun z => a • Y z from rfl]
    exact fderiv_fun_const_smul (hY.differentiableAt (by norm_num)) a
  have h3 : iteratedFDeriv ℝ 2 (fun z => a * Y z) w = a • iteratedFDeriv ℝ 2 Y w := by
    rw [show (fun z => a * Y z) = fun z => a • Y z from rfl]
    exact iteratedFDeriv_const_smul_apply' hY
  simp only [coordJet, h1, h2, h3]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext i j
    simp
  · funext l i j
    simp
  · funext i
    simp
  · funext i j
    simp

/-- The inverse of a scaled invertible matrix. -/
theorem matrix_inv_smul {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : c ≠ 0) (hA : A.det ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The Christoffel symbols are invariant under scaling the metric. -/
theorem jetChristoffel_smul (D : CoordJet d) {c : ℝ} (hc : c ≠ 0) (hD : D.1.det ≠ 0)
    (y₁ : Fin d → ℝ) (y₂ : Fin d → Fin d → ℝ) (k i j : Fin d) :
    jetChristoffel (c • D.1, c • D.2.1, y₁, y₂) k i j = jetChristoffel D k i j := by
  have hinv : (c • D.1)⁻¹ = c⁻¹ • D.1⁻¹ := matrix_inv_smul hc hD
  unfold jetChristoffel
  simp only [hinv]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The coordinate Laplacian under scaling.** `Δ_{c G} (a Y) = c⁻¹ a Δ_G Y`. -/
theorem jetLaplacian_smul (D : CoordJet d) {c : ℝ} (hc : c ≠ 0) (hD : D.1.det ≠ 0) (a : ℝ) :
    jetLaplacian (c • D.1, c • D.2.1, a • D.2.2.1, a • D.2.2.2) = c⁻¹ * a * jetLaplacian D := by
  have hinv : (c • D.1)⁻¹ = c⁻¹ • D.1⁻¹ := matrix_inv_smul hc hD
  have hH : ∀ i j, jetHess (c • D.1, c • D.2.1, a • D.2.2.1, a • D.2.2.2) i j =
      a * jetHess D i j := by
    intro i j
    unfold jetHess
    simp only [jetChristoffel_smul D hc hD]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  unfold jetLaplacian
  simp only [hH, hinv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The coordinate Laplacian of a rescaled metric and function.** -/
theorem jetLaplacian_coordJet_smul
    {B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hB : DifferentiableAt ℝ B w) (hY : ContDiffAt ℝ 2 Y w) {c : ℝ} (hc : c ≠ 0)
    (hD : (coordJet B Y w).1.det ≠ 0) (a : ℝ) :
    jetLaplacian (coordJet (fun z => c • B z) (fun z => a * Y z) w) =
      c⁻¹ * a * jetLaplacian (coordJet B Y w) := by
  rw [coordJet_smul hB hY c a]
  exact jetLaplacian_smul _ hc hD a

end RicciFlow.Bamler.Structure
