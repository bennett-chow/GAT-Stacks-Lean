import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Basis independence of the paired metric density and Haar normalization

This small consumer isolates the normalization needed to compare the actual
accepted and donor Riemannian volume constructions. No volume is redefined.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Module

namespace Smoothability.SpinSpinCCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- Changing the normalizing parallelepiped changes Haar by the inverse absolute determinant. -/
theorem basis_addHaar_change (b c : Basis n ℝ E) :
    c.addHaar = ENNReal.ofReal |(b.det c)⁻¹| • b.addHaar := by
  let L := (b.equiv c (Equiv.refl n)).toContinuousLinearEquiv
  have hmap : b.map L.toLinearEquiv = c := by
    ext i
    exact b.equiv_apply i c (Equiv.refl n)
  have hdet : LinearMap.det L.toLinearMap = b.det c := Basis.det_basis c b
  have hn : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [hdet]
    exact (b.isUnit_det c).ne_zero
  have h := map_linearMap_addHaar_eq_smul_addHaar b.addHaar hn
  change Measure.map L b.addHaar = _ at h
  rw [b.map_addHaar L, hmap, hdet] at h
  exact h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gram determinant changes by the square of the same determinant. -/
theorem gramDet_change_basis (b c : Basis n ℝ E) (B : LinearMap.BilinForm ℝ E) :
    (LinearMap.BilinForm.toMatrix c B).det =
      (b.det c) ^ 2 * (LinearMap.BilinForm.toMatrix b B).det := by
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Basis.det_apply]
  ring

/-- The Haar scaling and metric density scaling cancel exactly, even without regularity of B. -/
theorem weightedHaar_basis_independent (b c : Basis n ℝ E)
    (B : E → LinearMap.BilinForm ℝ E) (U : Set E) :
    (c.addHaar.restrict U).withDensity
        (fun y => ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix c (B y)).det)) =
      (b.addHaar.restrict U).withDensity
        (fun y => ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b (B y)).det)) := by
  have hn : b.det c ≠ 0 := (b.isUnit_det c).ne_zero
  have hdens : (fun y => ENNReal.ofReal
      (Real.sqrt (LinearMap.BilinForm.toMatrix c (B y)).det)) =
      ENNReal.ofReal |b.det c| • (fun y => ENNReal.ofReal
        (Real.sqrt (LinearMap.BilinForm.toMatrix b (B y)).det)) := by
    funext y
    rw [gramDet_change_basis b c (B y), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg _)]
    rfl
  rw [basis_addHaar_change b c, Measure.restrict_smul, withDensity_smul_measure, hdens,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul]
  have hc : ENNReal.ofReal |(b.det c)⁻¹| * ENNReal.ofReal |b.det c| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, inv_mul_cancel₀ hn,
      abs_one, ENNReal.ofReal_one]
  rw [hc, one_smul]

end Smoothability.SpinSpinCCompatibility
