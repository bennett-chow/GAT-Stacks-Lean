/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianTuple
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Determinant of the Schwarzschild metric in the global bolt coordinates -/

noncomputable section

open Matrix Module
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

def radialGram {n : ℕ} (a b : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then a else 0) + b * (x i * x j)

theorem det_radialGram {n : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (radialGram a b x).det = a^n * (1 + b/a * ‖x‖^2) := by
  let row (i : Fin n) := b / a * x i
  have h : radialGram a b x =
      a • (1 + replicateCol Unit (fun i => x i) * replicateRow Unit row) := by
    ext i j
    simp only [radialGram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
      Matrix.one_apply,Matrix.mul_apply,Fintype.sum_unique,
      replicateCol_apply,replicateRow_apply,row]
    split_ifs <;> field_simp
    ring
  rw [h,Matrix.det_smul,det_one_add_replicateCol_mul_replicateRow,Fintype.card_fin]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change b/a*x k*x k = _
  ring

abbrev CartIndex := Fin 2 ⊕ Fin 3

def cartBasis : Basis CartIndex ℝ Model :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).map
    (WithLp.prodContinuousLinearEquiv 2 ℝ E2 E3).symm.toLinearEquiv)

private theorem cartBasis_inl (i : Fin 2) :
    cartBasis (.inl i) = WithLp.toLp 2 (EuclideanSpace.single i 1,0) := by
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · exact ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod_apply_inl_fst _ i).trans
      (EuclideanSpace.basisFun_apply _ _ _)
  · exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod_apply_inl_snd _ i

private theorem cartBasis_inr (i : Fin 3) :
    cartBasis (.inr i) = WithLp.toLp 2 (0,EuclideanSpace.single i 1) := by
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod_apply_inr_fst _ i
  · exact ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.prod_apply_inr_snd _ i).trans
      (EuclideanSpace.basisFun_apply _ _ _)

theorem cartBasis_inner (i j : CartIndex) : ⟪cartBasis i, cartBasis j⟫ =
    (if i = j then (1:ℝ) else 0) := by
  cases i <;> cases j <;>
    simp [cartBasis_inl,cartBasis_inr,WithLp.prod_inner_apply,EuclideanSpace.inner_single_right,
      Eq.comm]

theorem cartGram_eq_blocks (m : ℝ) (z : Model) :
    Matrix.of (fun i j => cartMetricField m z (cartBasis i) (cartBasis j)) =
      Matrix.fromBlocks
        (radialGram (m / cartRadius m z) ((cartRadius m z + m) / (4 * m^2 * cartRadius m z))
          (planeL z))
        0 0 (radialGram (cartRadius m z^2 / polarSq z) ((1-cartRadius m z^2)/polarSq z^2)
          (polarL z)) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [Matrix.of_apply,cartMetricField_apply,cartBasis_inl,cartBasis_inl]
      change _ * ⟪EuclideanSpace.single i (1:ℝ), EuclideanSpace.single j (1:ℝ)⟫ +
        _ * (⟪planeL z, EuclideanSpace.single i (1:ℝ)⟫ *
          ⟪planeL z, EuclideanSpace.single j (1:ℝ)⟫) +
        _ * ⟪(0:E3),0⟫ + _ * (⟪polarL z,0⟫ * ⟪polarL z,0⟫) = _
      simp [radialGram,EuclideanSpace.inner_single_right,Eq.comm,mul_ite]
    | inr j =>
      rw [Matrix.of_apply,cartMetricField_apply,cartBasis_inl,cartBasis_inr]
      change _ * ⟪EuclideanSpace.single i (1:ℝ),(0:E2)⟫ + _ * (_ * ⟪planeL z,0⟫) +
        _ * ⟪(0:E3),EuclideanSpace.single j 1⟫ + _ * (⟪polarL z,0⟫ * _) = _
      simp
  | inr i =>
    cases j with
    | inl j =>
      rw [Matrix.of_apply,cartMetricField_apply,cartBasis_inr,cartBasis_inl]
      change _ * ⟪(0:E2),EuclideanSpace.single j 1⟫ + _ * (⟪planeL z,0⟫ * _) +
        _ * ⟪EuclideanSpace.single i (1:ℝ),(0:E3)⟫ + _ * (_ * ⟪polarL z,0⟫) = _
      simp
    | inr j =>
      rw [Matrix.of_apply,cartMetricField_apply,cartBasis_inr,cartBasis_inr]
      change _ * ⟪(0:E2),0⟫ + _ * (⟪planeL z,0⟫ * ⟪planeL z,0⟫) +
        _ * ⟪EuclideanSpace.single i (1:ℝ), EuclideanSpace.single j (1:ℝ)⟫ +
        _ * (⟪polarL z, EuclideanSpace.single i (1:ℝ)⟫ *
          ⟪polarL z, EuclideanSpace.single j (1:ℝ)⟫) = _
      simp [radialGram,EuclideanSpace.inner_single_right,Eq.comm,mul_ite]

theorem det_cartGram {m : ℝ} (hm : 0 < m) (z : chartDomain) :
    (Matrix.of (fun i j => cartMetricField m z.val (cartBasis i) (cartBasis j))).det =
      (cartRadius m z.val)^4 / (polarSq z.val)^3 := by
  let r := cartRadius m z.val
  let s := polarSq z.val
  have hr : 0 < r := cartRadius_pos hm _
  have hs : 0 < s := z.property
  have hX : ‖planeL z.val‖^2 = 4*m*(r-m) := by
    dsimp [r]
    rw [cartRadius_eq]
    field_simp
    ring
  have hY : ‖polarL z.val‖^2 = s := (polarSq_eq _).symm
  rw [cartGram_eq_blocks,Matrix.det_fromBlocks_zero₂₁]
  change (radialGram (m/r) ((r+m)/(4*m^2*r)) _).det *
    (radialGram (r^2/s) ((1-r^2)/s^2) _).det = _
  rw [det_radialGram (by positivity : m/r ≠ 0),det_radialGram (by positivity : r^2/s ≠ 0),hX,hY]
  change _ = r^4/s^3
  field_simp
  ring

end DifferentialGeometry.Schwarzschild
