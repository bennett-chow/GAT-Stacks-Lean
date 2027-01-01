/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SourcePerturbation
import HarmonicMaps.Analysis.Calculus.JacobianEnergy
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# First variation of the actual source energy density

For a family equal to id+tX near zero, with X C1 and Lipschitz, the actual
inverse-Jacobian density has the expected derivative. An operator bound gives
one integrable domination for any L2 vector field, so the integral is
differentiable with that derivative. No C2 assumption is needed.

For an arbitrary measure this is a coefficient-density integral. Its
identification with a Sobolev map's transported energy uses Lebesgue measure
and the separate source-pullback theorem.
-/

section
noncomputable section
open Filter
open scoped Topology NNReal InnerProductSpace
namespace Homeomorph
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The determinant of the actual inverse derivative is the reciprocal of the
forward determinant at the inverse point, proved from the actual chain rule. -/
theorem det_fderiv_symm_of_contDiff (Φ : E ≃ₜ E)
    (hΦ : ContDiff ℝ 1 Φ) (hi : ContDiff ℝ 1 Φ.symm) (y : E) :
    (fderiv ℝ Φ.symm y).det = ((fderiv ℝ Φ (Φ.symm y)).det)⁻¹ := by
  have hchain := ((hΦ.differentiable_one (Φ.symm y)).hasFDerivAt).comp y
    (hi.differentiable_one y).hasFDerivAt
  have hid : (Φ : E → E) ∘ Φ.symm = id := funext Φ.apply_symm_apply
  rw [hid] at hchain
  have hprod := hchain.unique (hasFDerivAt_id y)
  have hdet := congrArg (fun A : E →L[ℝ] E => A.det) hprod
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_comp, LinearMap.det_id] at hdet
  exact eq_inv_of_mul_eq_one_right hdet

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The first derivative of the literal inverse-Jacobian source energy density.
The spatial derivatives, the inverse points and their parameter dependence are
all those of the SAME family Φ_t(x)=x+tX(x), locally in t. -/
theorem hasDerivAt_source_energy_density
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hLipX : LipschitzWith L X) (hX : ContDiff ℝ 1 X) (y v : E) :
    HasDerivAt (fun t => |(fderiv ℝ (Φ t).symm y).det| *
      ‖(fderiv ℝ (Φ t) ((Φ t).symm y)).adjoint v‖ ^ 2)
      (2 * ⟪v, (fderiv ℝ X y).adjoint v⟫_ℝ -
        LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap * ‖v‖ ^ 2) 0 := by
  have hA := hasDerivAt_fderiv_at_symm_of_eventually_eq_add_smul Φ hΦ hLipX hX y
  have hzero : (Φ 0 : E → E) = id := by
    funext x
    simpa only [zero_smul, add_zero, id_eq] using hΦ.self_of_nhds x
  have hA0 : fderiv ℝ (Φ 0) ((Φ 0).symm y) = 1 := by
    rw [hzero]
    exact (hasFDerivAt_id _).fderiv
  have hd := ContinuousLinearMap.hasDerivAt_inv_abs_det_mul_adjoint_norm_sq_of_eq_one
    hA hA0 v
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * L < 1 := by
    have hc : Continuous (fun t : ℝ => ‖t‖₊ * L) := continuous_nnnorm.mul_const L
    have hp : ‖(0 : ℝ)‖₊ * L < 1 := by simp
    exact hc.continuousAt.eventually (eventually_lt_nhds hp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hΦ, hsmall] with t ht hs
  obtain ⟨hf, hi, _, _, _, _⟩ :=
    (Φ t).contDiff_symm_of_eq_add_smul t ht hX hLipX hs
  rw [det_fderiv_symm_of_contDiff (Φ t) hf hi y, abs_inv]

end Homeomorph
end

end

section
noncomputable section
open Filter Function MeasureTheory Set
open scoped Topology NNReal InnerProductSpace

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The integral of the actual inverse-Jacobian source energy density is
first-order differentiable at zero for an L2 vector field and a C1 Lipschitz
source variation. Both integrability of the derivative and the integral
identity are derived. -/
theorem hasDerivAt_integral_source_energy_density
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hLipX : LipschitzWith L X) (hX : ContDiff ℝ 1 X)
    {μ : Measure E} {g : E → E} (hg : MemLp g 2 μ) :
    Integrable (fun y => 2 * ⟪g y, (fderiv ℝ X y).adjoint (g y)⟫_ℝ -
      LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap * ‖g y‖ ^ 2) μ ∧
    HasDerivAt (fun t => ∫ y, |(fderiv ℝ (Φ t).symm y).det| *
      ‖(fderiv ℝ (Φ t) ((Φ t).symm y)).adjoint (g y)‖ ^ 2 ∂μ)
      (∫ y, 2 * ⟪g y, (fderiv ℝ X y).adjoint (g y)⟫_ℝ -
        LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap * ‖g y‖ ^ 2 ∂μ) 0 := by
  let A (t : ℝ) (y : E) : E →L[ℝ] E :=
    1 + t • fderiv ℝ X ((Φ t).symm y)
  let F (t : ℝ) (y : E) : ℝ := |(A t y).det|⁻¹ * ‖(A t y).adjoint (g y)‖ ^ 2
  let D (y : E) : ℝ := 2 * ⟪g y, (fderiv ℝ X y).adjoint (g y)⟫_ℝ -
    LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap * ‖g y‖ ^ 2
  have hA0 (y : E) : A 0 y = 1 := by simp [A]
  have hF0 (y : E) : F 0 y = ‖g y‖ ^ 2 := by
    simp [F, hA0, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.det]
  have hAc (t : ℝ) : Continuous (A t) :=
    continuous_const.add (((hX.continuous_fderiv one_ne_zero).comp
      (Φ t).symm.continuous).const_smul t)
  have hEval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hFmeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have ha := (ContinuousLinearMap.adjoint.continuous.comp (hAc t)).aestronglyMeasurable (μ := μ)
    have hv := hEval.comp_aestronglyMeasurable (ha.prodMk hg.aestronglyMeasurable)
    exact ((ContinuousLinearMap.continuous_det.comp (hAc t)).abs.aestronglyMeasurable.inv₀).mul
      (hv.norm.pow 2)
  have hFi : Integrable (F 0) μ := by
    change Integrable (fun y => F 0 y) μ
    simpa only [hF0] using hg.norm.integrable_sq
  have hTrace : Continuous (fun B : E →L[ℝ] E => LinearMap.trace ℝ E B.toLinearMap) :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
  have hDm : AEStronglyMeasurable D μ := by
    have hdx := hX.continuous_fderiv one_ne_zero
    have ha := (ContinuousLinearMap.adjoint.continuous.comp hdx).aestronglyMeasurable (μ := μ)
    have hv := hEval.comp_aestronglyMeasurable (ha.prodMk hg.aestronglyMeasurable)
    exact ((hg.aestronglyMeasurable.inner hv).const_mul 2).sub
      (((hTrace.comp hdx).aestronglyMeasurable).mul (hg.aestronglyMeasurable.norm.pow 2))
  have hDeriv (y : E) : HasDerivAt (fun t => F t y) (D y) 0 :=
    ContinuousLinearMap.hasDerivAt_inv_abs_det_mul_adjoint_norm_sq_of_eq_one
      (hasDerivAt_id_add_smul_fderiv_symm Φ hΦ hLipX hX y) (hA0 y) (g y)
  obtain ⟨C, hC⟩ := ContinuousLinearMap.exists_inv_abs_det_adjoint_norm_sq_sub_le (E := E)
  let s : Set ℝ := {t | ‖t‖ * (L : ℝ) < 1 / 2}
  have hs : s ∈ 𝓝 0 := by
    have hc : Continuous (fun t : ℝ => ‖t‖ * (L : ℝ)) := continuous_norm.mul_const _
    exact hc.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  have hBound (y : E) (t : ℝ) (ht : t ∈ s) :
      ‖F t y - F 0 y‖ ≤ ((C : ℝ) * (L : ℝ) * ‖g y‖ ^ 2) * ‖t - 0‖ := by
    have hAerr : ‖A t y - 1‖ ≤ ‖t‖ * (L : ℝ) := by
      simp only [A, add_sub_cancel_left, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hLipX) (norm_nonneg t)
    have hh := hC (A t y) (hAerr.trans ht.le) (g y)
    rw [hF0, Real.norm_eq_abs, sub_zero]
    calc
      |F t y - ‖g y‖ ^ 2| ≤ (C : ℝ) * ‖A t y - 1‖ * ‖g y‖ ^ 2 := hh
      _ ≤ (C : ℝ) * (‖t‖ * (L : ℝ)) * ‖g y‖ ^ 2 := by
        gcongr
      _ = (C : ℝ) * (L : ℝ) * ‖g y‖ ^ 2 * ‖t‖ := by ring
  let T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hTDm : AEStronglyMeasurable (T ∘ D) μ :=
    T.continuous.comp_aestronglyMeasurable hDm
  have hTDeriv : ∀ᵐ y ∂μ, HasFDerivAt (fun t => F t y) (T (D y)) 0 :=
    Eventually.of_forall (fun y => (hDeriv y).hasFDerivAt)
  obtain ⟨hTDi, hInt⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' hs
    (fun t _ => hFmeas t) hFi hTDm
    (Eventually.of_forall hBound) (hg.norm.integrable_sq.const_mul ((C : ℝ) * (L : ℝ)))
    hTDeriv
  have hDi : Integrable D μ := by
    simpa [T, Function.comp_def] using! hTDi.apply_continuousLinearMap (1 : ℝ)
  have hIntD : HasDerivAt (fun t => ∫ y, F t y ∂μ) (∫ y, D y ∂μ) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    simpa only [Function.comp_def, ContinuousLinearMap.integral_comp_comm _ hDi] using! hInt
  refine ⟨hDi, hIntD.congr_of_eventuallyEq ?_⟩
  filter_upwards [hΦ, hs] with t ht hsmall
  have hsmall' : ‖t‖₊ * L < 1 := by
    apply NNReal.coe_lt_coe.mp
    simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_one]
    exact hsmall.trans (by norm_num)
  obtain ⟨hf, hi, hDf, _, _, _⟩ :=
    (Φ t).contDiff_symm_of_eq_add_smul t ht hX hLipX hsmall'
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change |(fderiv ℝ (Φ t).symm y).det| *
    ‖(fderiv ℝ (Φ t) ((Φ t).symm y)).adjoint (g y)‖ ^ 2 = F t y
  rw [det_fderiv_symm_of_contDiff (Φ t) hf hi y, abs_inv, (hDf _).fderiv]
  rfl

end Homeomorph
end

end
