/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.TimeTraceCongruence
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Within-time metric traces in different finite-dimensional vector spaces -/

noncomputable section
open Set Matrix
open scoped Matrix BigOperators
namespace RicciFlow.Analysis.Matrix
variable {ι κ V W : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private theorem matrix_equiv_mul_inverse
    (bv : Module.Basis ι ℝ V) (bw : Module.Basis κ ℝ W) (e : V ≃ₗ[ℝ] W) :
    LinearMap.toMatrix bv bw e.toLinearMap * LinearMap.toMatrix bw bv e.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp bw bv bw]
  have hh : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext; simp
  rw [hh, LinearMap.toMatrix_id]

private theorem matrix_bilin_equiv
    (bv : Module.Basis ι ℝ V) (bw : Module.Basis κ ℝ W) (e : V ≃ₗ[ℝ] W)
    (G : LinearMap.BilinForm ℝ W) (H : LinearMap.BilinForm ℝ V)
    (heq : ∀ v w, H v w = G (e v) (e w)) :
    LinearMap.BilinForm.toMatrix bv H =
      (LinearMap.toMatrix bv bw e.toLinearMap)ᵀ * LinearMap.BilinForm.toMatrix bw G *
        LinearMap.toMatrix bv bw e.toLinearMap := by
  have hh : H = G.comp e.toLinearMap e.toLinearMap := by ext v w; exact heq v w
  rw [hh]
  exact LinearMap.BilinForm.toMatrix_comp bw bv G e.toLinearMap e.toLinearMap

/-- A fixed linear equivalence preserving the actual bilinear families also
preserves their within-time metric traces, using arbitrary bases on the two
spaces. Only agreement on the stated time set is required. -/
theorem trace_inv_mul_derivWithin_of_bilinear_equiv
    (bv : Module.Basis ι ℝ V) (bw : Module.Basis κ ℝ W) (e : V ≃ₗ[ℝ] W)
    (G : ℝ → LinearMap.BilinForm ℝ W) (H : ℝ → LinearMap.BilinForm ℝ V)
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t)
    (hG : IsUnit (LinearMap.BilinForm.toMatrix bw (G t)).det)
    (hd : ∀ i j, DifferentiableWithinAt ℝ (fun r => G r (bw i) (bw j)) S t)
    (heq : ∀ r ∈ S, ∀ v w, H r v w = G r (e v) (e w)) :
    trace ((LinearMap.BilinForm.toMatrix bv (H t))⁻¹ *
      Matrix.of (fun i j => derivWithin (fun r => H r (bv i) (bv j)) S t)) =
    trace ((LinearMap.BilinForm.toMatrix bw (G t))⁻¹ *
      Matrix.of (fun i j => derivWithin (fun r => G r (bw i) (bw j)) S t)) := by
  let P := LinearMap.toMatrix bv bw e.toLinearMap
  let Q := LinearMap.toMatrix bw bv e.symm.toLinearMap
  have hPQ : P * Q = 1 := matrix_equiv_mul_inverse bv bw e
  have hQP : Q * P = 1 := matrix_equiv_mul_inverse bw bv e.symm
  have hmatrix (r : ℝ) (hr : r ∈ S) :
      LinearMap.BilinForm.toMatrix bv (H r) =
        Pᵀ * LinearMap.BilinForm.toMatrix bw (G r) * P :=
    matrix_bilin_equiv bv bw e (G r) (H r) (heq r hr)
  have hh := trace_inv_mul_derivWithin_congruence
    (fun r => LinearMap.BilinForm.toMatrix bw (G r))
    (fun r => LinearMap.BilinForm.toMatrix bv (H r)) P Q hPQ hQP ht hS hG
    (by simpa only [LinearMap.BilinForm.toMatrix_apply] using hd) hmatrix
  simpa only [LinearMap.BilinForm.toMatrix_apply] using hh
end RicciFlow.Analysis.Matrix
