/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Probability.CenteredCovariance
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Covariance eigendirections and linear images

A probability measure with finite second moment controls any linear image in a unit
covariance eigendirection by the mean squared image of displacement from any center.
The argument works in a real Hilbert source and a Banach target; it does not depend
on finite-dimensional spectral theory. Zero eigenvalues are included.

Source: the linear-algebra step of Chow--Jiang--Naber, `Chapter7.tex`,
`p:energy_est_secondmoment`, snapshot `received-2026-10-23`.
-/

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The centered covariance operator as a vector-valued second-moment integral. -/
theorem centeredCovarianceOperator_apply [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (v : E) :
    centeredCovarianceOperator μ v = ∫ x, ⟪v, x - ∫ z, z ∂μ⟫ • (x - ∫ z, z ∂μ) ∂μ := by
  have hc : MemLp (fun x => x - ∫ z, z ∂μ) 2 μ := hμ.sub (memLp_const _)
  have hi : Integrable (fun x => ⟪v, x - ∫ z, z ∂μ⟫ • (x - ∫ z, z ∂μ)) μ :=
    memLp_one_iff_integrable.mp ((hc.const_inner v).smul hc)
  apply ext_inner_right ℝ
  intro w
  rw [centeredCovarianceOperator_inner_eq_integral hμ]
  have hh := integral_inner (𝕜 := ℝ) hi w
  simp only [inner_smul_right] at hh
  exact hh.trans (real_inner_comm _ _)

/-- The second displacement in the covariance integral can be centered at any point.
The probability normalization makes the omitted constant term vanish. -/
theorem centeredCovarianceOperator_apply_eq_integral_sub [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (v y : E) :
    centeredCovarianceOperator μ v = ∫ x, ⟪v, x - ∫ z, z ∂μ⟫ • (x - y) ∂μ := by
  have hc : MemLp (fun x => x - ∫ z, z ∂μ) 2 μ := hμ.sub (memLp_const _)
  have ha := hc.const_inner (𝕜 := ℝ) v
  have hi : Integrable (fun x => ⟪v, x - ∫ z, z ∂μ⟫ • (x - ∫ z, z ∂μ)) μ :=
    memLp_one_iff_integrable.mp (ha.smul hc)
  have hz : (∫ x, ⟪v, x - ∫ z, z ∂μ⟫ ∂μ) = 0 := by
    rw [integral_inner (hc.integrable (by norm_num))]
    have hm : Integrable (fun x : E => x) μ := hμ.integrable (by norm_num)
    rw [integral_sub hm (integrable_const _)]
    simp
  have he (x : E) : ⟪v, x - ∫ z, z ∂μ⟫ • (x - y) =
      ⟪v, x - ∫ z, z ∂μ⟫ • (x - ∫ z, z ∂μ) +
        ⟪v, x - ∫ z, z ∂μ⟫ • ((∫ z, z ∂μ) - y) := by
    rw [← smul_add]
    congr 1
    abel
  simp_rw [he]
  rw [integral_add hi ((ha.integrable (by norm_num)).smul_const _),
    integral_smul_const, hz, zero_smul, add_zero]
  exact centeredCovarianceOperator_apply hμ v

/-- A unit covariance eigenvector controls its image under any continuous linear map. -/
theorem covariance_eigenvalue_mul_norm_sq_le
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {v : E} {eigenvalue : ℝ} (hv : ‖v‖ = 1)
    (heig : centeredCovarianceOperator μ v = eigenvalue • v) (y : E) :
    eigenvalue * ‖L v‖ ^ 2 ≤ ∫ x, ‖L (x - y)‖ ^ 2 ∂μ := by
  have hc : MemLp (fun x => x - ∫ z, z ∂μ) 2 μ := hμ.sub (memLp_const _)
  have ha := hc.const_inner (𝕜 := ℝ) v
  have hb : MemLp (fun x => x - y) 2 μ := hμ.sub (memLp_const _)
  have hsq : (∫ x, ⟪v, x - ∫ z, z ∂μ⟫ ^ 2 ∂μ) = eigenvalue := by
    have hh := centeredCovarianceOperator_inner_eq_integral hμ v v
    rw [heig] at hh
    simpa only [real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
      mul_one, ← pow_two] using hh.symm
  have heigenvalue : 0 ≤ eigenvalue := by rw [← hsq]; exact integral_nonneg fun x => sq_nonneg _
  by_cases hzero : eigenvalue = 0
  · rw [hzero, zero_mul]
    exact integral_nonneg fun x => sq_nonneg _
  have heigenvaluepos := lt_of_le_of_ne heigenvalue (Ne.symm hzero)
  have he : (∫ x, ⟪v, x - ∫ z, z ∂μ⟫ • L (x - y) ∂μ) = eigenvalue • L v := by
    simp_rw [← map_smul]
    have hip : Integrable (fun x => ⟪v, x - ∫ z, z ∂μ⟫ • (x - y)) μ :=
      memLp_one_iff_integrable.mp (ha.smul hb)
    rw [L.integral_comp_comm hip,
      ← centeredCovarianceOperator_apply_eq_integral_sub hμ v y, heig]
  have hcs := norm_integral_smul_sq_le ha (L.comp_memLp' hb)
  simp only [Function.comp_def] at hcs
  rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq] at hcs
  apply (mul_le_mul_iff_right₀ heigenvaluepos).mp
  nlinarith only [hcs]
end ProbabilityTheory
