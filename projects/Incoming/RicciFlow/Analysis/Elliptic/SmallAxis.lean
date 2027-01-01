/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskAtlas
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Fitting a rescaled coordinate disk into a prescribed neighborhood -/

open Filter Set Metric
open scoped ContDiff Topology

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : E →L[ℝ] E} {γ : ℂ → E}

/-- The Cauchy–Riemann equation pulls back under a real dilation
on any disk lying strictly inside the allowed radius. -/
theorem isChartDisk_rescale (hg : ContDiff ℝ ∞ γ) {s r : ℝ}
    (cr : ∀ z : ℂ, ‖z‖ < s → fderiv ℝ γ z I = J (fderiv ℝ γ z 1))
    (hr : 0 < r) (rs : r < s) : IsChartDisk J (fun y => γ (r • y)) := by
  have scale : ContDiff ℝ ∞ (fun w : ℂ => r • w) := by fun_prop
  refine ⟨hg.comp scale, fun z hz => ?_⟩
  have cont : Continuous (fun w : ℂ => ‖r • w‖) := scale.continuous.norm
  have small : ‖r • z‖ < s := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hz).trans_lt rs
  have mem : ∀ᶠ w in 𝓝 z, ‖r • w‖ < s :=
    cont.continuousAt.eventually (gt_mem_nhds small)
  filter_upwards [mem] with w hw
  rw [fderiv_comp_smul, _root_.smul_apply,
    _root_.smul_apply, cr _ hw, map_smul]

/-- A common dilation takes a finite list of germ conditions,
expressed as one neighborhood, to the entire closed disk. -/
theorem exists_small_axis {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0 : ℂ), P z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ z : ℂ, ‖z‖ < 2 * r → P z := by
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp h
  let r := min s ε / 2
  refine ⟨r, by unfold r; positivity, ?_, ?_⟩
  · exact (half_lt_self (lt_min hs he)).trans_le (min_le_right _ _)
  intro z hz
  apply sub
  rw [mem_ball, dist_zero_right]
  unfold r at hz
  linarith [min_le_left s ε]

end Complex
