/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJacobian

/-! # Moving holomorphic vectors in a real frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- No invertibility of the rank-one perturbation is needed.
The central basis can be any real basis. -/
def nativeDiscFrameContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (G : E →L[ℝ] E →L[ℝ] ℝ),
    (∀ x y, G x y = G y x) → (∀ x, x ≠ 0 → 0 < G x x) →
    ∀ (v : E) (α : E →L[ℂ] ℂ) (z : ℂ),
    let J := fun w : E => w - (z * α w) • v
    let H := Matrix.of (fun i j => G (e i) (e j))
    let B := Matrix.of (fun i j => G (J (e i)) (J (e j)))
    H.PosDef ∧ B.PosSemidef ∧ B.det = ‖1 - z * α v‖ ^ 4 * H.det

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem row_det (u : E) (l : E →ₗ[ℂ] ℂ) :
    LinearMap.det (1 + l.smulRight u : E →ₗ[ℂ] E) = 1 + l u := by
  let d := Module.finBasis ℂ E
  rw [← LinearMap.det_toMatrix d, map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_smulRight,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  have ht := congrArg l (d.sum_repr u)
  simp only [map_sum, map_smul, smul_eq_mul] at ht
  congr 1
  simpa only [dotProduct, Function.comp_apply, mul_comm] using ht

omit [FiniteDimensional ℂ E] in
private theorem frame_positive (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ x y, G x y = G y x)
    (hp : ∀ x, x ≠ 0 → 0 < G x x) :
    (G.toBilinForm.toMatrix e).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    rw [conjTranspose_apply, star_trivial, LinearMap.BilinForm.toMatrix_apply,
      LinearMap.BilinForm.toMatrix_apply]
    exact hs _ _
  · intro c hc
    rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact hp _ ((LinearEquiv.map_ne_zero_iff _).mpr hc)

/-- The real determinant is the norm square of the complex
determinant. It occurs twice in the pulled real Gram matrix. -/
theorem native_disc_frame : nativeDiscFrameContract := by
  intro E _ _ _ e G hs hp v α z J H B
  let T : E →ₗ[ℂ] E := 1 + α.toLinearMap.smulRight ((-z) • v)
  let U := T.restrictScalars ℝ
  let C := LinearMap.toMatrix e e U
  have hu (x : E) : U x = J x := by
    change x + α x • (-z) • v = x - (z * α x) • v
    rw [smul_smul, mul_neg, mul_comm, neg_smul, sub_eq_add_neg]
  have hd : C.det = ‖1 - z * α v‖ ^ 2 := by
    unfold C U T
    rw [LinearMap.det_toMatrix, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, row_det, map_smul, smul_eq_mul, neg_mul, ← sub_eq_add_neg]
    rfl
  have hh : G.toBilinForm.toMatrix e = H := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hpos : H.PosDef := hh ▸ frame_positive e G hs hp
  have he : Cᴴ * H * C = B := by
    rw [conjTranspose_eq_transpose_of_trivial, ← hh]
    unfold C
    rw [← LinearMap.BilinForm.toMatrix_comp]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change G (U (e i)) (U (e j)) = G (J (e i)) (J (e j))
    rw [hu, hu]
  rw [← he]
  refine ⟨hpos, hpos.posSemidef.conjTranspose_mul_mul_same C, ?_⟩
  rw [det_mul, det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose, hd]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
