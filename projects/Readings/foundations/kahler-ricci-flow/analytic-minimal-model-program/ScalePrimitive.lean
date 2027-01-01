/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.HorizontalTrace

/-! # Control of a coordinate second moment by a lower Levi bound -/

open MeasureTheory Set Filter Complex
open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In this patch the smooth scale potential β has a positive lower
bound in coordinate directions. The smooth function Q p dominates
squared distance from p and vanishes there. This allows product norms,
which need not come from an inner product. -/
def ControlsLeviScale (J : E →L[ℝ] E) (β : E → ℝ) (L : Set E) (B : ℝ) : Prop :=
  ContDiff ℝ ∞ β ∧ ∀ p ∈ L, ∃ Q : E → ℝ, ContDiff ℝ ∞ Q ∧ Q p = 0 ∧
    (∀ x ∈ L, ‖x - p‖ ^ 2 ≤ Q x) ∧
    ∀ x ∈ L, ∀ v : E,
      let H := fderiv ℝ (fderiv ℝ (fun y => B * β y - Q y)) x
      0 ≤ H v v + H (J v) (J v)

variable {J : E →L[ℝ] E} {β : E → ℝ} {L : Set E} {B : ℝ}

/-- Apply submean to Bβ minus the squared-distance majorant, taking
the center of the particular disk as the base of the majorant. -/
theorem ControlsLeviScale.integral (control : ControlsLeviScale J β L B)
    (sq : ∀ v, J (J v) = -v) {γ : ℂ → E} (h : IsChartDisk J γ)
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → γ z ∈ L)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    (∫ i : Circle, ‖γ i - γ 0‖ ^ 2 ∂ν) ≤ B * ((∫ i : Circle, β (γ i) ∂ν) - β (γ 0)) := by
  obtain ⟨Q, hq, zero, big, lower⟩ := control.2 _ (inside 0 (by simp))
  let F : E → ℝ := fun y => B * β y - Q y
  have hf : ContDiff ℝ ∞ F := (contDiff_const.mul control.1).sub hq
  have sign (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ diskLevi (F ∘ γ) z := by
    rw [h.trace sq hf hz]
    exact div_nonneg (lower _ (inside _ hz.le) _) (by norm_num)
  have sub := submean_of_diskLevi_nonneg (hf.comp h.1) sign ν
  have cg : Continuous (fun i : Circle => γ i) := h.1.continuous.comp continuous_subtype_val
  have ih {v : Circle → ℝ} (cv : Continuous v) : Integrable v ν :=
    cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iq : Integrable (fun i : Circle => Q (γ i)) ν := ih (hq.continuous.comp cg)
  have ib : Integrable (fun i : Circle => β (γ i)) ν := ih (control.1.continuous.comp cg)
  have ig : Integrable (fun i : Circle => ‖γ i - γ 0‖ ^ 2) ν :=
    ih ((cg.sub continuous_const).norm.pow 2)
  refine (integral_mono ig iq (fun i => big _ (inside _ (Circle.norm_coe i).le))).trans ?_
  change B * β (γ 0) - Q (γ 0) ≤ ∫ i : Circle, B * β (γ i) - Q (γ i) ∂ν at sub
  rw [zero, sub_zero, integral_sub (ib.const_mul B) iq, integral_const_mul] at sub
  linarith

end Real
