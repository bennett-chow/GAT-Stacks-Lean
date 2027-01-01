/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Convolution.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # Convolution of a weak directional difference

The weak equation controls a difference of two directional derivatives. No
individual weak derivative, or bound on an individual derivative, is assumed.
The translated compact kernel is a genuine allowed local test function.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set
open scoped Convolution ContDiff
namespace MeasureTheory
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure P} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Mollification commutes with a weak directional difference on every region
where the translated kernel is an allowed test. This is applicable to the
antisymmetric exterior derivative without individual weak partial derivatives. -/
theorem fderiv_convolution_sub_of_weak_equation
    {f g h : P → F} (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (u v : P) {S : Set P}
    (hweak : ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ y, (fderiv ℝ φ y u) • f y - (fderiv ℝ φ y v) • g y ∂μ) =
        -∫ y, φ y • h y ∂μ)
    {κ : P → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : P)
    (hsupport : ∀ y, x - y ∈ tsupport κ → y ∈ S) :
    fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x u -
      fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x v =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) x := by
  let φ : P → ℝ := fun y => κ (x - y)
  have hφ : ContDiff ℝ ∞ φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hφS : tsupport φ ⊆ S := fun y hy =>
    hsupport y (tsupport_comp_subset_preimage κ (continuous_const.sub continuous_id) hy)
  have hφd (y w : P) : fderiv ℝ φ y w = -(fderiv ℝ κ (x - y) w) := by
    have hd := (hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (κ ∘ (fun y : P => x - y)) y w = _
    rw [hd.fderiv]
    simp
  have hfi : Integrable (fun y => fderiv ℝ κ (x - y) u • f y) μ :=
    ((hc.fderiv_apply ℝ u).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) hf x).integrable_swap
  have hgi : Integrable (fun y => fderiv ℝ κ (x - y) v • g y) μ :=
    ((hc.fderiv_apply ℝ v).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) hg x).integrable_swap
  have he := hweak φ hφ hφc hφS
  simp_rw [hφd, neg_smul, neg_sub_neg] at he
  rw [integral_sub hgi hfi] at he
  rw [fderiv_convolution_left_apply _ hc (hκ.of_le (by simp)) hf,
    fderiv_convolution_left_apply _ hc (hκ.of_le (by simp)) hg,
    convolution_lsmul_swap, convolution_lsmul_swap, convolution_lsmul_swap]
  apply neg_injective
  change -((∫ y, fderiv ℝ κ (x - y) u • f y ∂μ) -
    ∫ y, fderiv ℝ κ (x - y) v • g y ∂μ) = _
  rw [neg_sub]
  exact he


omit [SFinite μ] in
/-- Evaluation of an operator-valued convolution is the convolution of the
actual evaluated coefficients. -/
theorem convolution_clm_apply {κ : P → ℝ} (hκ : Continuous κ)
    (hc : HasCompactSupport κ) {omega : P → P →L[ℝ] F}
    (homega : LocallyIntegrable omega μ) (x v : P) :
    (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun y => omega y v)) x := by
  rw [convolution_def, convolution_def,
    ContinuousLinearMap.integral_apply
      (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ homega x)]
  rfl

/-- Convolution of a coefficient one-form has the prescribed antisymmetric
actual derivative whenever its two coefficient components satisfy the local
weak equation. No separate weak derivative of either component is input. -/
theorem fderiv_convolution_alternating_of_weak_equation
    {omega : P → P →L[ℝ] F} (homega : LocallyIntegrable omega μ)
    {h : P → F} (u v : P) {S : Set P}
    (hweak : ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ y, (fderiv ℝ φ y u) • omega y v -
        (fderiv ℝ φ y v) • omega y u ∂μ) = -∫ y, φ y • h y ∂μ)
    {κ : P → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : P)
    (hsupport : ∀ y, x - y ∈ tsupport κ → y ∈ S) :
    fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x u v -
      fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x v u =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) x := by
  have hv (w : P) : LocallyIntegrable (fun y => omega y w) μ :=
    fun y => (ContinuousLinearMap.apply ℝ F w).integrableAtFilter_comp (homega y)
  have hdiff := (hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hκ homega).differentiable (by simp)
  have hd (a b : P) :
      fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) x a b =
        fderiv ℝ (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun y => omega y b)) x a := by
    have he : (fun y => (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] omega) y b) =
        κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fun y => omega y b) :=
      funext fun y => convolution_clm_apply hκ.continuous hc homega y b
    rw [← he, fderiv_clm_apply (hdiff x) (differentiableAt_const b)]
    simp
  rw [hd u v, hd v u]
  exact fderiv_convolution_sub_of_weak_equation (hv v) (hv u) u v hweak hκ hc x hsupport

end MeasureTheory
