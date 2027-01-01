/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.L2Dilation
import DifferentialGeometry.Analysis.Integration.Lp.AffineDilation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Actual inward normal L2 traces on trimmed cubical faces

Zero extension and strong dilation continuity yield the ordinary normal
trace of the literal radial extension on each strictly trimmed face. The
max-coordinate specialization derives its eventual active face; neither
seam matching nor a whole untrimmed-face trace is assumed.
-/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace MeasureTheory

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem isCompact_trimmed_face (h δ : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin d) | ‖y.ofLp‖ ≤ h - δ} := by
  have hset : {y : EuclideanSpace ℝ (Fin d) | ‖y.ofLp‖ ≤ h - δ} =
      WithLp.toLp 2 '' closedBall (0 : Fin d → ℝ) (h - δ) := by
    ext y
    constructor
    · intro hy
      change ‖y.ofLp‖ ≤ h - δ at hy
      exact ⟨y.ofLp, by simpa only [mem_closedBall, dist_zero_right] using hy, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      change ‖z‖ ≤ h - δ
      simpa only [mem_closedBall, dist_zero_right] using hz
  rw [hset]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)

private theorem normal_slice_mem_face {h δ s : ℝ} (hh : 0 < h)
    (hs : s < δ) (hsh : s < h)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y.ofLp‖ ≤ h - δ) :
    ‖((h / (h - s)) • y).ofLp‖ < h := by
  have hden : 0 < h - s := sub_pos.mpr hsh
  have hr : 0 ≤ h / (h - s) := (div_pos hh hden).le
  change ‖(h / (h - s)) • y.ofLp‖ < h
  rw [norm_smul, Real.norm_of_nonneg hr]
  calc
    h / (h - s) * ‖y.ofLp‖ ≤ h / (h - s) * (h - δ) :=
      mul_le_mul_of_nonneg_left hy hr
    _ < h := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith

/-- Actual normal slices of the positive-face degree-zero extension converge
in L² on every closed trimmed face. The face function is only assumed L² on
the original open face. The scale is h/(h-s), not a homothetic boundary trace. -/
theorem tendsto_eLpNorm_face_normal_slice_sub
    {f : EuclideanSpace ℝ (Fin d) → F} {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h)
    (hf : MemLp f 2 (volume.restrict {y | ‖y.ofLp‖ < h})) :
    Tendsto (fun s : ℝ => eLpNorm (fun y => f ((h / (h - s)) • y) - f y) 2
      (volume.restrict {y | ‖y.ofLp‖ ≤ h - δ})) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Q : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y.ofLp‖ < h}
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | ‖y.ofLp‖ ≤ h - δ}
  have hQ : MeasurableSet Q := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS : IsCompact S := isCompact_trimmed_face h δ
  have hzero : MemLp (Q.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hQ).mpr hf
  have hscale₀ : Tendsto (fun s : ℝ => h / (h - s)) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim := (tendsto_const_nhds (x := h)).div
      ((tendsto_const_nhds (x := h)).sub hid)
      (show h - 0 ≠ 0 by simpa only [sub_zero] using hh.ne')
    change Tendsto (fun s : ℝ => h / (h - s))
      (𝓝[>] (0 : ℝ)) (𝓝 (h / (h - 0))) at hlim
    simpa only [sub_zero, div_self hh.ne'] using hlim
  have hscale : Tendsto (fun s : ℝ => h / (h - s))
      (𝓝[>] 0) (𝓝[Ici 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hscale₀, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds] with s hs hsh
    change 0 < s at hs
    change 1 ≤ h / (h - s)
    exact (le_div_iff₀ (sub_pos.mpr hsh)).mpr (by linarith)
  have hlim :=
    (tendsto_eLpNorm_comp_add_smul_sub_on_bounded_nhdsWithin_one hzero
      (0 : EuclideanSpace ℝ (Fin d)) hS.isBounded).comp hscale
  simp only [smul_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with s hs
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
  change ‖y.ofLp‖ ≤ h - δ at hy
  have hyQ : y ∈ Q := by
    change ‖y.ofLp‖ < h
    exact lt_of_le_of_lt hy (by linarith)
  have hysQ : (h / (h - s)) • y ∈ Q :=
    normal_slice_mem_face hh hs (hs.trans hδh) hy
  rw [indicator_of_mem hysQ, indicator_of_mem hyQ]

/-- The cube's actual maximum-coordinate normalization has the same normal
trace. The proof derives that the displaced normal coordinate remains maximal
on the trimmed face, rather than assuming a radial trace identity. -/
theorem tendsto_eLpNorm_cubical_degreeZero_normal_slice_sub
    {f : EuclideanSpace ℝ (Fin d) → F} {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h)
    (hf : MemLp f 2 (volume.restrict {y | ‖y.ofLp‖ < h})) :
    Tendsto (fun s : ℝ => eLpNorm
      (fun y => f ((h / max |h - s| ‖y.ofLp‖) • y) - f y) 2
      (volume.restrict {y | ‖y.ofLp‖ ≤ h - δ})) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlim := tendsto_eLpNorm_face_normal_slice_sub hh hδ hδh hf
  apply hlim.congr'
  filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with s hs
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (isCompact_trimmed_face h δ).measurableSet] with y hy
  have hden : 0 < h - s := sub_pos.mpr (hs.trans hδh)
  have hyden : ‖y.ofLp‖ ≤ h - s := hy.trans (by linarith)
  rw [abs_of_pos hden, max_eq_left hyden]

end MeasureTheory
end
