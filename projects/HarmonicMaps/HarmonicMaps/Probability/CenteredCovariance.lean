/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.NormNum

/-!
# Centered covariance and projected second moments

The operator here is the Riesz representative of Mathlib's `covarianceBilin`.
It differs from Mathlib's uncentered `covarianceOperator`; the exact rank-one
subtraction formula and the Dirac case make this convention explicit.

The operator supplies a common interface for spectral best-plane approximation
and subsequent covariance-direction energy estimates. The bilinear form itself,
its positivity, and the Riesz construction are reused from Mathlib.

Source: Chow--Jiang--Naber, `Chapter7.tex`, `d:second_moment` and
`p:beta_second_moment`, manuscript snapshot `received-2026-10-23`.
-/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

section CompleteSpace
variable [CompleteSpace E]

/-- The Riesz operator of `covarianceBilin`. For probability measures with finite
second moment, this is the covariance operator centered at the barycenter.

Unlike Mathlib's `covarianceOperator`, this uses the centered bilinear form.
For general finite measures its center is the raw integral, in agreement with
`covarianceBilin`; normalize the measure before interpreting this as a barycenter. -/
noncomputable def centeredCovarianceOperator (μ : Measure E) : E →L[ℝ] E :=
  continuousLinearMapOfBilin (covarianceBilin μ)

/-- The defining bilinear-form identity of the centered covariance operator. -/
@[simp] theorem centeredCovarianceOperator_inner (x y : E) :
    ⟪centeredCovarianceOperator μ x, y⟫ = covarianceBilin μ x y := by
  simp [centeredCovarianceOperator]

/-- The centered covariance operator is symmetric and positive semidefinite. -/
theorem isPositive_centeredCovarianceOperator :
    (centeredCovarianceOperator μ).toLinearMap.IsPositive := by
  constructor
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, real_inner_comm _ x,
      centeredCovarianceOperator_inner, covarianceBilin_comm]
  intro x
  simp

/-- The integral formula for the centered covariance operator. -/
theorem centeredCovarianceOperator_inner_eq_integral [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (x y : E) :
    ⟪centeredCovarianceOperator μ x, y⟫ =
      ∫ z, ⟪x, z - ∫ u, u ∂μ⟫ * ⟪y, z - ∫ u, u ∂μ⟫ ∂μ := by
  rw [centeredCovarianceOperator_inner, covarianceBilin_apply hμ]
  rfl

/-- Projected centered energy is the sum of covariance energies along an
orthonormal basis of the subspace. -/
theorem integral_norm_starProjection_sub_sq [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (V : Submodule ℝ E) [V.HasOrthogonalProjection] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) :
    ∫ z, ‖V.starProjection (z - ∫ u, u ∂μ)‖ ^ 2 ∂μ =
      ∑ i, ⟪centeredCovarianceOperator μ (b i : E), (b i : E)⟫ := by
  have hcenter : MemLp (fun z ↦ z - ∫ u, u ∂μ) 2 μ := hμ.sub (memLp_const _)
  have hpoint (z : E) : ‖V.starProjection (z - ∫ u, u ∂μ)‖ ^ 2 =
      ∑ i, ⟪(b i : E), z - ∫ u, u ∂μ⟫ ^ 2 := by
    change ‖V.orthogonalProjectionOnto (z - ∫ u, u ∂μ)‖ ^ 2 = _
    rw [← b.sum_sq_inner_right]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ ↦ (hcenter.const_inner (b i : E)).integrable_sq)]
  apply Finset.sum_congr rfl
  intro i _
  rw [centeredCovarianceOperator_inner_eq_integral hμ]
  simp only [pow_two]

/-- Centering subtracts exactly the barycenter's rank-one contribution from the
uncentered second-moment operator. The probability normalization is essential. -/
theorem centeredCovarianceOperator_eq_covarianceOperator_sub_rankOne
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    centeredCovarianceOperator μ =
      covarianceOperator μ - rankOne ℝ (∫ u, u ∂μ) (∫ u, u ∂μ) := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [centeredCovarianceOperator_inner, covarianceBilin_apply_eq_cov hμ]
  have hc := covariance_eq_sub (hμ.const_inner x) (hμ.const_inner y)
  simp only [id_eq] at hc
  rw [hc]
  simp only [sub_apply, inner_sub_left, covarianceOperator_inner hμ,
    rankOne_apply, real_inner_smul_left]
  have hmean (v : E) : (∫ z, ⟪v, z⟫ ∂μ) = ⟪v, ∫ z, z ∂μ⟫ := by
    simpa only [id_eq] using integral_inner (hμ.integrable (by norm_num)) v
  rw [hmean x, hmean y]
  simp only [Pi.mul_apply, real_inner_comm]

/-- A point mass has zero centered covariance, including away from the origin. -/
@[simp] theorem centeredCovarianceOperator_dirac (a : E) :
    centeredCovarianceOperator (Measure.dirac a) = 0 := by
  have hμ : MemLp id 2 (Measure.dirac a) :=
    (memLp_congr_ae (by simp [Filter.EventuallyEq] :
      id =ᵐ[Measure.dirac a] fun _ ↦ a)).2 (memLp_const a)
  ext x
  apply ext_inner_right ℝ
  intro y
  simp [centeredCovarianceOperator_inner_eq_integral hμ]

end CompleteSpace

variable [FiniteDimensional ℝ E]

/-- The trace of the centered covariance operator is the total centered energy. -/
theorem integral_norm_sub_sq_eq_trace_centeredCovarianceOperator
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ z, ‖z - ∫ u, u ∂μ‖ ^ 2 ∂μ =
      (centeredCovarianceOperator μ).toLinearMap.trace ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hcenter : MemLp (fun z ↦ z - ∫ u, u ∂μ) 2 μ := hμ.sub (memLp_const _)
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ ↦ (hcenter.const_inner (b i)).integrable_sq),
    LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm, centeredCovarianceOperator_inner_eq_integral hμ]
  simp only [pow_two]

end ProbabilityTheory
