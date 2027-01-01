/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.CompactTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Local classical directional equations give the actual weak identity

The coefficients are C1 only on an open testing domain. No global extension
regularity or integrability hypothesis is imposed: compact support of the test
supplies all three integrability conditions in the pinned integration-by-parts
theorem.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure P} [IsAddHaarMeasure μ]

/-- The actual directional derivative of a locally C1 function satisfies the
compact-test integration-by-parts identity on an open domain. -/
theorem ContDiffOn.integral_test_fderiv
    {U : Set P} (hU : IsOpen U) {f : P → F} (hf : ContDiffOn ℝ 1 f U)
    (u : P) {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    (∫ y, (fderiv ℝ φ y u) • f y ∂μ) = -∫ y, φ y • fderiv ℝ f y u ∂μ := by
  have hdφ : Continuous (fun y => fderiv ℝ φ y u) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdf : ContinuousOn (fun y => fderiv ℝ f y u) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hf.continuousOn.integrable_smul_of_hasCompactSupport hdφ (hc.fderiv_apply ℝ u)
      ((tsupport_fderiv_apply_subset ℝ (f := φ) u).trans hs) (μ := μ))
    (hdf.integrable_smul_of_hasCompactSupport hφ.continuous hc hs (μ := μ))
    (hf.continuousOn.integrable_smul_of_hasCompactSupport hφ.continuous hc hs (μ := μ))
    (fun y _ => hφ.differentiable one_ne_zero y)
    (fun y hy => hf.differentiableOn_one.differentiableAt (hU.mem_nhds (hs hy)))
  exact neg_eq_iff_eq_neg.mp he.symm

namespace MeasureTheory

/-- An actual classical antisymmetric directional equation on an open domain
implies its distributional equation, with the negative sign from integration
by parts. Neither coefficient needs a regular extension outside the domain. -/
theorem weak_directional_difference_of_contDiffOn
    {U : Set P} (hU : IsOpen U) {f g h : P → F}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) (u v : P)
    (he : ∀ x ∈ U, fderiv ℝ f x u - fderiv ℝ g x v = h x) :
    ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • f y - (fderiv ℝ φ y v) • g y ∂μ) =
        -∫ y, φ y • h y ∂μ := by
  intro φ hφ hc hs
  have hdu : Continuous (fun y => fderiv ℝ φ y u) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdv : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : P => u) U)
  have hdg := (hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
    (continuousOn_const : ContinuousOn (fun _ : P => v) U)
  rw [integral_sub
    (hf.continuousOn.integrable_smul_of_hasCompactSupport hdu (hc.fderiv_apply ℝ u)
      ((tsupport_fderiv_apply_subset ℝ (f := φ) u).trans hs))
    (hg.continuousOn.integrable_smul_of_hasCompactSupport hdv (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ (f := φ) v).trans hs)),
    hf.integral_test_fderiv hU u (hφ.of_le (by simp)) hc hs,
    hg.integral_test_fderiv hU v (hφ.of_le (by simp)) hc hs]
  have hi : (∫ y, φ y • fderiv ℝ f y u ∂μ) - (∫ y, φ y • fderiv ℝ g y v ∂μ) =
      ∫ y, φ y • h y ∂μ := by
    rw [← integral_sub (hdf.integrable_smul_of_hasCompactSupport hφ.continuous hc hs)
      (hdg.integrable_smul_of_hasCompactSupport hφ.continuous hc hs)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change φ y • fderiv ℝ f y u - φ y • fderiv ℝ g y v = φ y • h y
      rw [← smul_sub]
      by_cases hy : y ∈ U
      · rw [he y hy]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))]
        simp
  rw [← hi]
  abel

end MeasureTheory
