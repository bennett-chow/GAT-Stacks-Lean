/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.GramDeterminant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exact Jacobian and tangential metric density in scalar coordinates -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace RicciFlow.Analysis.Manifold.Coarea

/-- Changing an actual coordinate frame multiplies its metric volume density
by the absolute determinant of the actual linear change. -/
theorem sqrt_gram_linearMap {n : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (Matrix.of fun i j => B (A (EuclideanSpace.single i 1))
      (A (EuclideanSpace.single j 1))).det =
      |A.det| * Real.sqrt (Matrix.of fun i j : Fin n =>
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hd := B.det_gram_eq_sq_mul_det_toMatrix b (A ∘ b)
  have hb : LinearMap.BilinForm.toMatrix b B =
      Matrix.of (fun i j : Fin n => B (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) := by
    ext i j
    rfl
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one, hb] at hd
  simp only [Function.comp_def, b, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply] at hd
  rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The exact scalar coarea density law for any nonnegative symmetric metric
form, with the same actual inverse-coordinate map in all tangential vectors. -/
theorem abs_det_mul_metric_density_mul_dual_norm {n : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hB : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (z : EuclideanSpace ℝ (Fin (n + 1)))
    (hhead : B z (A (EuclideanSpace.single 0 1)) = 1)
    (htail : ∀ i : Fin n, B z (A (EuclideanSpace.single i.succ 1)) = 0)
    (hz : 0 < B z z) :
    |A.toLinearEquiv.toLinearMap.det| *
      Real.sqrt (Matrix.of fun i j : Fin (n + 1) =>
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det * Real.sqrt (B z z) =
      Real.sqrt (Matrix.of fun i j : Fin n =>
        B (A (EuclideanSpace.single i.succ 1)) (A (EuclideanSpace.single j.succ 1))).det := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map A.toLinearEquiv
  have hb (i : Fin (n + 1)) : b i = A (EuclideanSpace.single i 1) := by
    simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  have he := sqrt_gram_det_mul_dual_norm B b z (by simpa only [hb] using hhead)
    (by simpa only [hb] using htail) hz
    (by exact (posSemidef_bilin_gram B hB hpos (fun i : Fin n => b i.succ)).det_nonneg)
  simp only [hb] at he
  have hA := sqrt_gram_linearMap B A.toLinearEquiv.toLinearMap
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hA
  rw [hA] at he
  exact he

end RicciFlow.Analysis.Manifold.Coarea
