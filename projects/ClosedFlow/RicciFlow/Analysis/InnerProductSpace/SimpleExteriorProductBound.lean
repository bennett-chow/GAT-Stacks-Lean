/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.ExteriorPowerNorm
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # The coefficient-one bound for simple exterior products

The canonical exterior Hilbert norm is bounded by the product of the vector norms,
including empty and dependent families.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace
open Module InnerProductSpace

namespace exteriorPower

private theorem sqrt_det_gram_le_prod_norm_of_finrank
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {l : ℕ} (h : finrank ℝ V = Fintype.card (Fin l)) (v : Fin l → V) :
    Real.sqrt (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖ := by
  let b := gramSchmidtOrthonormalBasis h v
  have hb : b.toBasis.det v = ∏ i, ⟪b i, v i⟫ :=
    gramSchmidtOrthonormalBasis_det h v
  have hg : (Matrix.gram ℝ v).det = (b.toBasis.det v) ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul b, Matrix.det_mul,
      Matrix.det_conjTranspose]
    simp only [Module.Basis.det_apply, pow_two]
    congr 1
  rw [hg, Real.sqrt_sq_eq_abs, hb, Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) (v i)

/-- The canonical Hilbert norm of a simple exterior product has coefficient-one product bound. -/
theorem norm_ιMulti_le_prod_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (l : ℕ) (v : Fin l → V) :
    ‖ιMulti ℝ l v‖ ≤ ∏ i, ‖v i‖ := by
  classical
  rw [norm_ιMulti_eq_sqrt_det_gram]
  by_cases hv : LinearIndependent ℝ v
  · let w := Module.Basis.span hv
    have hg : Matrix.gram ℝ v = Matrix.gram ℝ w := by
      ext i j
      simp [w, Matrix.gram_apply]
    rw [hg]
    simpa [w] using
      sqrt_det_gram_le_prod_norm_of_finrank (finrank_span_eq_card hv) w
  · have hg : (Matrix.gram ℝ v).det = 0 := by
      by_contra hn
      exact hv (Matrix.linearIndependent_of_det_gram_ne_zero hn)
    rw [hg, Real.sqrt_zero]
    exact Finset.prod_nonneg (fun i _ => norm_nonneg (v i))

end exteriorPower
