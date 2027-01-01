/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback

/-! # Real Gram determinants in changing projection frames -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The source frame e need not be canonical. Its transition
from the target frame b contributes a constant determinant.
The identity includes singular complex maps. -/
def nativeDiscJacobianChangeContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (b e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (K : E →L[ℂ] E) (G : E →L[ℝ] E →L[ℝ] ℝ),
    let H := Matrix.of (fun i j => G (b i) (b j))
    let B := Matrix.of (fun i j => G (K (e i)) (K (e j)))
    (b.toMatrix e).det ≠ 0 ∧
      B.det = H.det * ‖K.det‖ ^ 4 * (b.toMatrix e).det ^ 2

open Matrix

/-- The real matrix for K uses the two specified bases.
Factor the fixed transition before restricting the determinant
from complex to real scalars. -/
theorem native_disc_jacobian_change : nativeDiscJacobianChangeContract := by
  intro E _ _ _ b e K G H B
  let U := K.toLinearMap.restrictScalars ℝ
  let C := LinearMap.toMatrix e b U
  have hn : (b.toMatrix e).det ≠ 0 := by
    have hi := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip e)
    rw [det_mul, det_one] at hi
    exact left_ne_zero_of_mul (show _ ≠ 0 from hi.trans_ne one_ne_zero)
  have hc : C = b.toMatrix e * LinearMap.toMatrix e e U := by
    rw [basis_toMatrix_mul_linearMap_toMatrix]
  have hd : C.det = (b.toMatrix e).det * ‖K.det‖ ^ 2 := by
    rw [hc, det_mul, LinearMap.det_toMatrix]
    unfold U
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have hh : G.toBilinForm.toMatrix b = H := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have he : Cᵀ * H * C = B := by
    rw [← hh]
    unfold C
    rw [← LinearMap.BilinForm.toMatrix_comp]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  refine ⟨hn, ?_⟩
  rw [← he, det_mul, det_mul, det_transpose, hd]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
