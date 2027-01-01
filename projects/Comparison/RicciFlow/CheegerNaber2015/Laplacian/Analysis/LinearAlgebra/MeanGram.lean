/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.TriangularNormalization
import Mathlib.Probability.Moments.Variance

/-! Exact normalization of averaged Gram matrices. The L¹ formulation is the
algebraic normalization in CN15 Claim 1, equations (3.50)--(3.52).
No estimate of the distance of the triangular matrix from the identity is claimed. -/

noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A squared error bound on a probability space controls the error of the mean. -/
theorem abs_integral_sub_le_of_sq_error [IsProbabilityMeasure μ]
    {f : X → ℝ} {c ε : ℝ} (hε : 0 ≤ ε)
    (hf : MemLp (fun x => f x - c) 2 μ)
    (herror : (∫ x, (f x - c) ^ 2 ∂μ) ≤ ε ^ 2) :
    |(∫ x, f x ∂μ) - c| ≤ ε := by
  have hi : Integrable (fun x => f x - c) μ := hf.integrable (by norm_num)
  have hfi : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add (integrable_const c)
  have heq : (∫ x, f x - c ∂μ) = (∫ x, f x ∂μ) - c := by
    rw [integral_sub hfi (integrable_const c)]
    simp
  have hv := variance_nonneg (fun x => f x - c) μ
  rw [variance_eq_sub hf] at hv
  change 0 ≤ (∫ x, (f x - c) ^ 2 ∂μ) - (∫ x, f x - c ∂μ) ^ 2 at hv
  rw [heq] at hv
  have hh : ((∫ x, f x ∂μ) - c) ^ 2 ≤ ε ^ 2 := by linarith
  nlinarith [sq_abs ((∫ x, f x ∂μ) - c), abs_nonneg ((∫ x, f x ∂μ) - c)]
end MeasureTheory

namespace Matrix
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Entrywise integrals preserve positive semidefiniteness of real matrices. -/
theorem posSemidef_integral_of_ae (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) :
    Matrix.PosSemidef (fun i j => ∫ x, F x i j ∂μ) := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change (∫ x, F x j i ∂μ) = ∫ x, F x i j ∂μ
    apply integral_congr_ae
    filter_upwards [hpsd] with x hx
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hx.isHermitian
    simpa only [conjTranspose_apply, star_trivial] using hh
  · intro v
    have hterm (i j : Fin n) : Integrable (fun x => v i * (F x i j * v j)) μ :=
      ((hint i j).mul_const (v j)).const_mul (v i)
    have hrow (i : Fin n) : Integrable (fun x => ∑ j, v i * (F x i j * v j)) μ :=
      integrable_finsetSum _ fun j _ => hterm i j
    have hi : 0 ≤ ∫ x, star v ⬝ᵥ (F x *ᵥ v) ∂μ :=
      integral_nonneg_of_ae (hpsd.mono fun _ hx => hx.dotProduct_mulVec_nonneg v)
    have heq : (∫ x, star v ⬝ᵥ (F x *ᵥ v) ∂μ) =
        star v ⬝ᵥ ((fun i j => ∫ x, F x i j ∂μ) *ᵥ v) := by
      simp only [star_trivial, dotProduct, mulVec, mul_sum]
      rw [integral_finsetSum _ (fun i _ => hrow i)]
      apply sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      simp only [integral_const_mul, integral_mul_const]
    rwa [heq] at hi

/-- Small mean-square Gram errors give one positive lower triangular matrix
that normalizes the actual mean matrix exactly. The measure is normalized;
there is no absolute volume lower-bound input. -/
theorem exists_lower_triangular_normalization_of_mean_sq_error
    [IsProbabilityMeasure μ] (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (n : ℝ) * ε < 1)
    (hmem : ∀ i j, MemLp (fun x => F x i j - if i = j then 1 else 0) 2 μ)
    (herror : ∀ i j, (∫ x, (F x i j - if i = j then 1 else 0) ^ 2 ∂μ) ≤ ε ^ 2) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, F x i j ∂μ
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  have hint (i j : Fin n) : Integrable (fun x => F x i j) μ := by
    have hh := ((hmem i j).integrable (by norm_num)).add
      (integrable_const (if i = j then (1 : ℝ) else 0))
    simpa only [Pi.add_def, sub_add_cancel] using hh
  have hclose (i j : Fin n) : |(∫ x, F x i j ∂μ) - if i = j then 1 else 0| ≤ ε :=
    MeasureTheory.abs_integral_sub_le_of_sq_error hε (hmem i j) (herror i j)
  have hdet := Matrix.det_ne_zero_of_entrywise_close hsmall hclose
  exact Matrix.PosDef.exists_lower_triangular_normalization
    ((posSemidef_integral_of_ae F hint hpsd).posDef_iff_det_ne_zero.mpr hdet)
end Matrix

namespace Matrix
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- The L¹ formulation used for adjacent-ball Gram normalization in CN Claim 1. -/
theorem exists_lower_triangular_normalization_of_mean_abs_error
    [IsProbabilityMeasure μ] (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (hpsd : ∀ᵐ x ∂μ, (F x).PosSemidef) {ε : ℝ} (hsmall : (n : ℝ) * ε < 1)
    (herror : ∀ i j, (∫ x, |F x i j - if i = j then 1 else 0| ∂μ) ≤ ε) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, F x i j ∂μ
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ 0 < A.det ∧ A * G * A.transpose = 1 := by
  have hclose (i j : Fin n) : |(∫ x, F x i j ∂μ) - if i = j then 1 else 0| ≤ ε := by
    have heq : (∫ x, F x i j - if i = j then 1 else 0 ∂μ) =
        (∫ x, F x i j ∂μ) - if i = j then 1 else 0 := by
      rw [integral_sub (hint i j) (integrable_const _)]
      simp
    rw [← heq]
    exact abs_integral_le_integral_abs.trans (herror i j)
  exact Matrix.PosDef.exists_lower_triangular_normalization
    ((posSemidef_integral_of_ae F hint hpsd).posDef_iff_det_ne_zero.mpr
      (Matrix.det_ne_zero_of_entrywise_close hsmall hclose))
end Matrix


namespace Matrix
open MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {k l : ℕ}

/-- Fixed matrix row operations commute with integrals of integrable Gram entries. -/
theorem integral_congruence (F : X → Matrix (Fin k) (Fin k) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (A : Matrix (Fin l) (Fin k) ℝ) :
    (fun i j => ∫ x, (A * F x * A.transpose) i j ∂μ) =
      A * Matrix.of (fun i j => ∫ x, F x i j ∂μ) * A.transpose := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_mul]
  have ht (a b) : Integrable (fun x => A i b * F x b a * A j a) μ :=
    ((hint b a).const_mul (A i b)).mul_const (A j a)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => ht a b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => ht a b)]
  simp only [integral_mul_const, integral_const_mul]
end Matrix
