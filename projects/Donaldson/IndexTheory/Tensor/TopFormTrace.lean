import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant

noncomputable section

open Module
open scoped BigOperators

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem apply_update_basis (omegaForm : E [⋀^Fin n]→L[ℝ] ℝ)
    (b : Basis (Fin n) ℝ E) (i : Fin n) (v : E) :
    omegaForm (Function.update (fun j => b j) i v) = omegaForm b * b.coord i v := by
  classical
  have hb : Basis.mk b.linearIndependent b.span_eq.ge = b := by
    apply Basis.eq_of_apply_eq
    intro j
    exact Basis.mk_apply _ _ j
  have hcoord := b.det_smul_mk_coord_eq_det_update b.linearIndependent b.span_eq.ge i
  rw [b.det_self, hb, one_smul] at hcoord
  have hd := congrArg (fun f => f (Function.update (fun j => b j) i v))
    (omegaForm.toAlternatingMap.eq_smul_basis_det b)
  change omegaForm (Function.update (fun j => b j) i v) =
    omegaForm b * b.det (Function.update (fun j => b j) i v) at hd
  rw [show b.det (Function.update (fun j => b j) i v) = b.coord i v from
    (congrArg (fun f : E →ₗ[ℝ] ℝ => f v) hcoord).symm] at hd
  exact hd

/-- The induced infinitesimal action on a top form is multiplication by the
trace of the endomorphism, computed in any basis. -/
theorem sum_apply_update_eq_sum_basis_mul
    (omegaForm : E [⋀^Fin n]→L[ℝ] ℝ) (b : Basis (Fin n) ℝ E)
    (L : E →L[ℝ] E) (v : Fin n → E) :
    (∑ i, omegaForm (Function.update v i (L (v i)))) =
      (∑ i, b.coord i (L (b i))) * omegaForm v := by
  classical
  let A := omegaForm.fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) L
  have hA (w : Fin n → E) : A w = ∑ i, omegaForm (Function.update w i (L (w i))) := by
    rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  have hAb : A b = (∑ i, b.coord i (L (b i))) * omegaForm b := by
    rw [hA]
    simp_rw [apply_update_basis]
    rw [← Finset.mul_sum, mul_comm]
  have hAv := congrArg (fun f => f v) (A.toAlternatingMap.eq_smul_basis_det b)
  have homegaFormv := congrArg (fun f => f v) (omegaForm.toAlternatingMap.eq_smul_basis_det b)
  change A v = A b * b.det v at hAv
  change omegaForm v = omegaForm b * b.det v at homegaFormv
  rw [← hA, hAv, hAb, homegaFormv, mul_assoc]

end ContinuousAlternatingMap
