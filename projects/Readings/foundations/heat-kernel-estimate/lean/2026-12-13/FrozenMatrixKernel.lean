import DifferentialGeometry.Analysis.Parabolic.Euclidean.Duhamel.FrozenPositiveDefinite
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Schauder.SecondDerivative
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # The heat kernel for a frozen inverse metric

A positive-definite diffusion matrix is reduced to the Euclidean heat equation by
its positive square root. The same linear change transports the actual Laplacian
and the heat kernel with its Lebesgue density.
-/

noncomputable section

open MeasureTheory Laplacian
open DifferentialGeometry.Analysis.Parabolic.Euclidean

namespace RicciFlow.FrozenMatrixKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean coordinates in a bundle chart at the frozen point. -/
abbrev Coordinates (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

/-- The Euclidean Laplacian of the pulled-back function is the original Hessian
contracted with the diffusion matrix. -/
theorem laplacian_pullback (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (u : Coordinates ι → ℝ) (hu : ContDiff ℝ 2 u) (y : Coordinates ι) :
    Δ (u ∘ spdSqrtEquiv A hA) y =
      matrixLap A (fderiv ℝ (fderiv ℝ u) (spdSqrtEquiv A hA y)) := by
  let B := spdSqrtEquiv A hA
  let e := EuclideanSpace.basisFun ι ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, ← spd_factorLap A hA]
  change (∑ i, iteratedFDeriv ℝ 2 (u ∘ (B : Coordinates ι →L[ℝ] Coordinates ι)) y
    ![e i, e i]) = ∑ i, fderiv ℝ (fderiv ℝ u) (B y) (B (e i)) (B (e i))
  rw [(B : Coordinates ι →L[ℝ] Coordinates ι).iteratedFDeriv_comp_right hu y (le_refl 2)]
  apply Finset.sum_congr rfl
  intro i _
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
-- End of laplacian_pullback

/-- The frozen heat kernel as a density with respect to Euclidean coordinate volume. -/
def frozenKernel (A : Matrix ι ι ℝ) (hA : A.PosDef) (t : ℝ) (x : Coordinates ι) : ℝ :=
  (Real.sqrt A.det)⁻¹ * heatKernel t ((spdSqrtEquiv A hA).symm x)

/-- The density of the frozen kernel transports integrals under the square root of A. -/
theorem kernel_change_of_variables (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (t : ℝ) (φ : Coordinates ι → ℝ) :
    (∫ x, frozenKernel A hA t x * φ x) =
      ∫ y, heatKernel t y * φ (spdSqrtEquiv A hA y) := by
  let B := spdSqrtEquiv A hA
  let g : Coordinates ι → ℝ := fun z => heatKernel t (B.symm z) * φ z
  have hd : 0 < Real.sqrt A.det := Real.sqrt_pos.2 hA.det_pos
  have hdet : LinearMap.det (B : Coordinates ι →ₗ[ℝ] Coordinates ι) = Real.sqrt A.det :=
    spdSqrt_det A hA
  have hm : Measure.map (B : Coordinates ι → Coordinates ι) volume =
      ENNReal.ofReal (Real.sqrt A.det)⁻¹ • volume := by
    have hp : 0 < LinearMap.det (B : Coordinates ι →ₗ[ℝ] Coordinates ι) := hdet ▸ hd
    simpa [hdet, abs_of_pos hd] using Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Coordinates ι)) hp.ne'
  calc
    (∫ x, frozenKernel A hA t x * φ x) = (Real.sqrt A.det)⁻¹ * ∫ z, g z := by
      simp only [g, B, frozenKernel, mul_assoc, integral_const_mul]
    _ = ∫ z, g z ∂Measure.map (B : Coordinates ι → Coordinates ι) volume := by
      rw [hm, integral_smul_measure]
      simp [ENNReal.toReal_ofReal, hd.le, smul_eq_mul]
    _ = ∫ y, g (B y) := integral_map_equiv B.toHomeomorph.toMeasurableEquiv g
    _ = ∫ y, heatKernel t y * φ (spdSqrtEquiv A hA y) := by
      simp only [g, ContinuousLinearEquiv.symm_apply_apply]
      rfl
-- End of kernel_change_of_variables

/-- At every positive time the frozen heat kernel has unit mass. -/
theorem frozen_kernel_mass (A : Matrix ι ι ℝ) (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (∫ x, frozenKernel A hA t x) = 1 := by
  simpa only [mul_one, integral_heatKernel ht] using
    kernel_change_of_variables A hA t (fun _ => 1)
-- End of frozen_kernel_mass

end RicciFlow.FrozenMatrixKernel
