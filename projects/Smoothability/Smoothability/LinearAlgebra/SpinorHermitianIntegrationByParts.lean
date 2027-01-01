/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorHermitianPairing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Original Hermitian integration by parts with a locally smooth second factor -/

public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology

namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Compact support of the original smooth test inside the open set gives all
three integrability assertions and Hermitian integration by parts. The second
factor is only required to be continuously differentiable on that open set. -/
theorem integrable_and_integral_spinorHermitian_fderiv_on
    (μ : Measure F) [IsAddHaarMeasure μ] (Ω : Set F) (hΩ : IsOpen Ω)
    (φ g : F → S) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) (hg : ContDiffOn ℝ 1 g Ω) (v : F) :
    Integrable (fun x => spinorHermitian (fderiv ℝ φ x v) (g x)) μ ∧
    Integrable (fun x => spinorHermitian (φ x) (fderiv ℝ g x v)) μ ∧
    Integrable (fun x => spinorHermitian (φ x) (g x)) μ ∧
    (∫ x, spinorHermitian (fderiv ℝ φ x v) (g x) ∂μ) =
      -(∫ x, spinorHermitian (φ x) (fderiv ℝ g x v) ∂μ) := by
  let B := spinorHermitianRealCLM
  have hφK : ContinuousOn φ (tsupport φ) := hφ.continuous.continuousOn
  have hgK : ContinuousOn g (tsupport φ) := hg.continuousOn.mono hs
  have hdφK : ContinuousOn (fun x => fderiv ℝ φ x v) (tsupport φ) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have hdgK : ContinuousOn (fun x => fderiv ℝ g x v) (tsupport φ) :=
    ((hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hs
  have hleft : Integrable (fun x => B (fderiv ℝ φ x v) (g x)) μ := by
    have hK : IntegrableOn (fun x => B (fderiv ℝ φ x v) (g x)) (tsupport φ) μ :=
      (B.continuous₂.comp_continuousOn (hdφK.prodMk hgK)).integrableOn_compact hc.isCompact
    apply hK.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp only [zero_apply, map_zero]
  have hright : Integrable (fun x => B (φ x) (fderiv ℝ g x v)) μ := by
    have hK : IntegrableOn (fun x => B (φ x) (fderiv ℝ g x v)) (tsupport φ) μ :=
      (B.continuous₂.comp_continuousOn (hφK.prodMk hdgK)).integrableOn_compact hc.isCompact
    apply hK.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [map_zero, zero_apply]
  have hvalue : Integrable (fun x => B (φ x) (g x)) μ := by
    have hK : IntegrableOn (fun x => B (φ x) (g x)) (tsupport φ) μ :=
      (B.continuous₂.comp_continuousOn (hφK.prodMk hgK)).integrableOn_compact hc.isCompact
    apply hK.integrable_of_forall_notMem_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [map_zero, zero_apply]
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (f := φ) (g := g) (v := v) (B := B) hleft hright hvalue
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => hg.differentiableOn_one.differentiableAt (hΩ.mem_nhds (hs hx)))
  have heq : (∫ x, B (fderiv ℝ φ x v) (g x) ∂μ) =
      -(∫ x, B (φ x) (fderiv ℝ g x v) ∂μ) := by
    simpa only [neg_neg] using (congrArg Neg.neg hparts).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [B, spinorHermitianRealCLM_apply] using hleft
  · simpa only [B, spinorHermitianRealCLM_apply] using hright
  · simpa only [B, spinorHermitianRealCLM_apply] using hvalue
  · simpa only [B, spinorHermitianRealCLM_apply] using heq

end Smoothability.PositiveCliffordQuaternionic
