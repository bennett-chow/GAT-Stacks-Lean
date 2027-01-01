/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.Order
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

/-! # Positive-semidefinite contraction of an actual Hessian at an extremum

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `hessian_nonpos_at_localMax` from private
`second_fderiv_nonpos_of_localMax` in `Analysis/Elliptic/Euclidean/DivergenceOperator.lean`.
Changes: the statement and argument are taken over with renamed variables, as a public lemma.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Matrix
open scoped Topology MatrixOrder
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A positive-semidefinite coefficient matrix contracts a nonpositive bilinear
form to a nonpositive scalar. The coefficient matrix may be degenerate. -/
theorem contraction_nonpos_of_posSemidef
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : ι → E) (hB : ∀ v, B v v ≤ 0) :
    ∑ i, ∑ j, A i j * B (e i) (e j) ≤ 0 := by
  classical
  let C := CFC.sqrt A
  have hC : C.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hCC : Cᴴ * C = A := by
    rw [hC.eq]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsum : (∑ i, ∑ j, A i j * B (e i) (e j)) =
      ∑ k, B (∑ i, C k i • e i) (∑ j, C k j • e j) := by
    rw [← hCC]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul,
      map_sum, _root_.sum_apply, map_smul, _root_.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  exact Finset.sum_nonpos fun k _ => hB _

/-- The actual Fréchet Hessian at a local maximum has nonpositive quadratic form. -/
theorem hessian_nonpos_at_localMax {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  have hn := DifferentialGeometry.Analysis.secondDirectional_nonneg_of_localMin
    hf.neg hmax.neg v
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun q => fderiv ℝ f q v) x v =
      fderiv ℝ (fderiv ℝ f) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hneg : (fun q => fderiv ℝ (fun y => -f y) q v) =
      (fun q => -(fderiv ℝ f q v)) := by
    funext q
    simp only [fderiv_fun_neg, _root_.neg_apply]
  rw [hneg, fderiv_fun_neg, _root_.neg_apply, heq] at hn
  linarith

/-- Every positive-semidefinite actual coefficient matrix contracts the actual
Hessian nonpositively at a twice continuously differentiable local maximum. -/
theorem hessian_contraction_nonpos_at_localMax {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (e : ι → E) :
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ f) x (e i) (e j) ≤ 0 :=
  contraction_nonpos_of_posSemidef A hA (fderiv ℝ (fderiv ℝ f) x) e
    (hessian_nonpos_at_localMax hf hmax)

end RicciFlow.Analysis.Parabolic.LocalCylinder
