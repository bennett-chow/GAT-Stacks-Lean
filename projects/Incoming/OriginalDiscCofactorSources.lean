/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCofactor
import OriginalDiscChartLiftSources

/-! # Inverse norm from the undivided projection minor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Estimate the inverse differential using the bounded
numerator before dividing. The exponent of Q is one in
all dimensions. The determinant hypothesis concerns the
numerator, in the original coordinates. -/
def nativeDiscMinorContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (C : ℝ), 0 < C →
    ∃ M : ℝ, 0 < M ∧ ∀ (s : E → ℂ) (b f : E → E) (x : E) (Q : ℝ),
      DifferentiableAt ℂ s x → DifferentiableAt ℂ f x → s • f =ᶠ[𝓝 x] b →
      Q ∈ Ioc (0 : ℝ) 1 → ‖s x‖ ≤ C →
      let W := nativeDiscNumerator s b x
      ‖W‖ ≤ C → Q ≤ C * ‖W.det‖ ^ 2 →
      ∃ D : E ≃L[ℂ] E, HasFDerivAt f (D : E →L[ℂ] E) x ∧
        ‖(D.symm : E →L[ℂ] E)‖ ≤ M / Q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem numerator_identity (s : E → ℂ) (b f : E → E) (x : E)
    (hs : DifferentiableAt ℂ s x) (hf : DifferentiableAt ℂ f x)
    (he : s • f =ᶠ[𝓝 x] b) :
    nativeDiscNumerator s b x = s x ^ 2 • fderiv ℂ f x := by
  have hd := (hs.hasFDerivAt.smul hf.hasFDerivAt).congr_of_eventuallyEq he.symm
  have hb : b x = s x • f x := he.eq_of_nhds.symm
  ext v
  unfold nativeDiscNumerator
  rw [hd.fderiv, hb]
  simp only [sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_add, smul_smul, sq]
  rw [mul_comm (fderiv ℂ s x v), add_sub_cancel_right]

private theorem minor_lower (C Q r : ℝ) (hc : 0 < C) (hq : Q ≤ 1) (hr : 0 ≤ r)
    (h : Q ≤ C * r ^ 2) : Q ≤ (C + 1) * r := by
  rcases le_total r 1 with h₁ | h₁
  · exact h.trans (mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by positivity))
  · exact hq.trans (one_le_mul_of_one_le_of_one_le (by linarith) h₁)

private theorem inverse_estimate [FiniteDimensional ℂ E] (G : E →L[ℂ] E)
    (Q M : ℝ) (hq : 0 < Q) (hm : 0 < M) (h : ∀ v, Q * ‖v‖ ≤ M * ‖G v‖) :
    ∃ D : E ≃L[ℂ] E, (D : E →L[ℂ] E) = G ∧ ‖(D.symm : E →L[ℂ] E)‖ ≤ M / Q := by
  have hi : Function.Injective G := by
    intro v w he
    have hh := h (v - w)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hq))
  let D := (LinearEquiv.ofInjectiveEndo G.toLinearMap hi).toContinuousLinearEquiv
  refine ⟨D, rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have hD : G (D.symm v) = v := D.apply_symm_apply v
  have ht := h (D.symm v)
  rw [hD, mul_comm Q] at ht
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hq).mpr ht

/-- Apply the cofactor equation before estimating any quotient.
Only positive height is needed at the inversion step. -/
theorem native_disc_minor : nativeDiscMinorContract := by
  intro E _ _ _ C hc
  obtain ⟨A, ha, hA⟩ := native_disc_cofactor (E := E) C
  refine ⟨(C + 1) * A * C ^ 2, by positivity, ?_⟩
  intro s b f x Q hs hf he hq hsc W hw hd
  obtain ⟨B, hb, hB⟩ := hA W hw
  have hlo := minor_lower C Q ‖W.det‖ hc hq.2 (norm_nonneg _) hd
  have hW : W = s x ^ 2 • fderiv ℂ f x := numerator_identity s b f x hs hf he
  suffices hh : ∀ v, Q * ‖v‖ ≤ (C + 1) * A * C ^ 2 * ‖fderiv ℂ f x v‖ by
    obtain ⟨D, hD, hnorm⟩ := inverse_estimate _ Q _ hq.1 (by positivity) hh
    exact ⟨D, hD.symm ▸ hf.hasFDerivAt, hnorm⟩
  intro v
  calc
    _ ≤ (C + 1) * ‖W.det‖ * ‖v‖ := mul_le_mul_of_nonneg_right hlo (norm_nonneg _)
    _ = (C + 1) * ‖B (W v)‖ := by rw [hB, norm_smul, mul_assoc]
    _ ≤ (C + 1) * (A * ‖W v‖) :=
      mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hb _) (by positivity)
    _ = (C + 1) * A * ‖s x‖ ^ 2 * ‖fderiv ℂ f x v‖ := by
      rw [hW, smul_apply, norm_smul, norm_pow]
      ring
    _ ≤ _ := by gcongr

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_minor))

end DifferentialGeometry.PDE.RicciFlow
end
