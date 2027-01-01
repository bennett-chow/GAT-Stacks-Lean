/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Thickening
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscQuotient

/-! # Uniform section estimates on compact charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The real weight contains the exceptional factor and the
frame norms. It may vanish. The two holomorphic factors refer
to the same local trivialization, before removing any zeros. -/
def nativeDiscPatch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K U : Set E) (q u : E → ℝ) (s : E → ℂ) (b : E → E) : Prop :=
  IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ 1 q U ∧ ContinuousOn u U ∧
  AnalyticOnNhd ℂ s U ∧ AnalyticOnNhd ℂ b U ∧
  ∀ z ∈ U, q z = u z * ‖s z‖ ^ 2 * ‖(nativeDiscNumerator s b z).det‖ ^ 2

/-- Bound the undivided sections, their derivatives and the
two remaining height factors on a compact neighborhood of K. -/
def nativeDiscCompactContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (K U : Set E) (q u : E → ℝ) (s : E → ℂ) (b : E → E),
    nativeDiscPatch K U q u s b →
    let W := nativeDiscNumerator s b
    AnalyticOnNhd ℂ W U ∧
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ K, ∀ z ∈ ball x r,
      z ∈ U ∧ ‖fderiv ℝ q z‖ ≤ C ∧ q z ≤ C * ‖s z‖ ^ 2 ∧ q z ≤ C * ‖(W z).det‖ ^ 2 ∧
      ‖s z‖ ≤ C ∧ ‖W z‖ ≤ C ∧ ‖fderiv ℂ (fun w => s w ^ 2) z‖ ≤ C ∧ ‖fderiv ℂ W z‖ ≤ C

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem analytic_minor {s : E → ℂ} {b : E → E} {U : Set E}
    (hs : AnalyticOnNhd ℂ s U) (hb : AnalyticOnNhd ℂ b U) :
    AnalyticOnNhd ℂ (nativeDiscNumerator s b) U := by
  intro z hz
  have hp := (hs z hz).fderiv.prod (hb z hz)
  have h := ((ContinuousLinearMap.smulRightL ℂ E E).analyticAt_bilinear _).comp hp
  exact ((hs z hz).smul (hb z hz).fderiv).sub h

/-- Take one maximum of the smooth quantities before restricting
to positive height. The real weight only needs continuity here. -/
theorem native_disc_compact : nativeDiscCompactContract := by
  intro E _ _ _ K U q u s b h W
  obtain ⟨hk, ho, hku, hq, hu, hs, hb, he⟩ := h
  have hw : AnalyticOnNhd ℂ W U := analytic_minor hs hb
  obtain ⟨r, hr, hsub⟩ := hk.exists_cthickening_subset_open ho hku
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let V := cthickening r K
  have hv : IsCompact V := hk.cthickening
  let P := fun z => max ‖fderiv ℝ q z‖
    (max (u z * ‖(W z).det‖ ^ 2) (max (u z * ‖s z‖ ^ 2)
      (max ‖s z‖ (max ‖W z‖ (max ‖fderiv ℂ (fun w => s w ^ 2) z‖ ‖fderiv ℂ W z‖)))))
  have hd : ContinuousOn (fun z => (W z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hw.continuousOn
  have hh : ContinuousOn P U := by
    exact (hq.continuousOn_fderiv_of_isOpen ho le_rfl).norm.sup
      ((hu.mul (hd.norm.pow 2)).sup ((hu.mul (hs.continuousOn.norm.pow 2)).sup
        (hs.continuousOn.norm.sup (hw.continuousOn.norm.sup
          ((hs.pow 2).fderiv.continuousOn.norm.sup hw.fderiv.continuousOn.norm)))))
  obtain ⟨C, hC⟩ := (hv.image_of_continuousOn (hh.mono hsub)).bddAbove
  refine ⟨hw, r, max 1 C, hr, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro x hx z hz
  have hzv := thickening_subset_cthickening r K (ball_subset_thickening hx r hz)
  have hzu := hsub hzv
  have hle : P z ≤ max 1 C := (hC (mem_image_of_mem P hzv)).trans (le_max_right _ _)
  simp only [P, max_le_iff] at hle
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hle
  refine ⟨hzu, h₀, ?_, ?_, h₃, h₄, h₅, h₆⟩
  · rw [he z hzu, mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · rw [he z hzu]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
