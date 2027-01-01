/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.VectorField
import RicciFlow.Geometry.Connection.EuclideanParallel
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean Hessians and an intrinsic Laplacian bound -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem hessFun_euclidean_eq_fderiv_fderiv {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (x v w : V) :
    hessFun (euclideanMetric (E := V)) f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  let Y : ContMDiffSection 𝓘(ℝ, V) V ∞ (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
    ⟨fun _ => w, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  have hh := hessFun_apply_field (euclideanMetric (E := V)) hf.contMDiff Y x v
  change hessFun (euclideanMetric (E := V)) f x v w = _ at hh
  have hc : (LeviCivita (euclideanMetric (E := V))) Y x v = 0 :=
    leviCivita_euclidean_const w x v
  rw [hc] at hh
  simp only [mvfderiv_eq_fderiv, map_zero, sub_zero] at hh
  change _ = fderiv ℝ (fun y => fderiv ℝ f y w) x v at hh
  rw [hh, fderiv_clm_apply ((hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x)
    (differentiableAt_const w)]
  simp

theorem abs_laplacian_euclidean_le_dim_mul_iteratedFDeriv_two {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : V) :
    |laplacian (LeviCivita (euclideanMetric (E := V))) (euclideanMetric (E := V)) f x| ≤
      (Module.finrank ℝ V : ℝ) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  classical
  let B := stdOrthonormalBasis ℝ V
  have hB : ∀ i j, (euclideanMetric (E := V)).inner x (B.toBasis i) (B.toBasis j) =
      if i = j then 1 else 0 := fun i j => B.inner_eq_ite i j
  rw [laplacian_eq_sum_hessFun _ f hf.contMDiff x B.toBasis hB]
  calc
    _ ≤ ∑ i, |hessFun (euclideanMetric (E := V)) f x (B i) (B i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ V), ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hessFun_euclidean_eq_fderiv_fderiv hf]
      have hh := (iteratedFDeriv ℝ 2 f x).le_opNorm (fun _ => B i)
      rw [iteratedFDeriv_two_apply] at hh
      simpa only [Real.norm_eq_abs, B.orthonormal.norm_eq_one i, Finset.prod_const_one,
        mul_one] using hh
    _ = _ := by simp
end DifferentialGeometry.Geometry.Operator
