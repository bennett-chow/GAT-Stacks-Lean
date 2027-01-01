/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Four.Phase.System
import RicciFlow.Analysis.Integration.Primitive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Reconstructing the Bryant profiles in physical distance

The second phase coordinate is the reciprocal warping. Integrating the potential
slope recovers the classical potential with any prescribed anchor value. -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace BryantFour

/-- Pointwise classical steady equations, energy and curvature signs on a regular orbit. -/
structure DistanceLaws (b F : ℝ → ℝ) (H r : ℝ) : Prop where
  pos : 0 < b r
  slope_pos : 0 < deriv b r
  concave : deriv (deriv b) r < 0
  radial : deriv (deriv F) r = 3 * deriv (deriv b) r / b r
  tangential : deriv F r * b r * deriv b r =
    b r * deriv (deriv b) r - 2 * (1 - deriv b r ^ 2)
  hamilton : H - deriv F r ^ 2 = -(deriv (deriv F) r + 3 * deriv F r * deriv b r / b r)

theorem DistanceLaws.congr {b B f F : ℝ → ℝ} {H r : ℝ}
    (h : DistanceLaws b f H r) (hb : B =ᶠ[𝓝 r] b) (hf : F =ᶠ[𝓝 r] f) :
    DistanceLaws B F H r := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  constructor <;>
    simp only [hb.eq_of_nhds, hb.deriv_eq, hb.deriv.deriv_eq, hf.deriv_eq, hf.deriv.deriv_eq]
  all_goals assumption

/-- The inverse warp and the anchored integral of the drift solve the equations, on the
same forward trajectory, with its original Hamilton energy. -/
theorem exists_tail_profiles {H a c : ℝ} (hH : 0 < H) (v₀ : ℝ)
    {u : ℝ → ℝ × ℝ} (hu : ContDiff ℝ ∞ u)
    (hode : ∀ r ∈ Ioi a, HasDerivAt u (Phase.field H (u r)) r ∧
      0 < (u r).1 ∧ 0 < (u r).2 ∧ (Phase.field H (u r)).1 < 0) :
    ∃ W F : ℝ → ℝ, ContDiffOn ℝ ∞ W (Ioi a) ∧ ContDiff ℝ ∞ F ∧
      (∀ r, W r = ((u r).2)⁻¹) ∧ F c = v₀ ∧
      (∀ r, deriv F r = 3 * (u r).1 * (u r).2 - Phase.drift H (u r).1 (u r).2) ∧
      ∀ r ∈ Ioi a, DistanceLaws W F H r := by
  let p := fun r => (u r).1
  let w := fun r => (u r).2
  let W := fun r => (w r)⁻¹
  let V := fun r => 3 * p r * w r - Phase.drift H (p r) (w r)
  let F := fun r => v₀ + ∫ z in c..r, V z
  have hV : ContDiff ℝ ∞ V :=
    ((contDiff_const.mul hu.fst).mul hu.snd).sub ((Phase.contDiff_drift hH ∞).comp hu)
  have hFd (r : ℝ) : HasDerivAt F (V r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hV.continuous.intervalIntegrable _ _)
      (hV.continuous.stronglyMeasurableAtFilter _ _) hV.continuous.continuousAt).const_add v₀
  have hF' : deriv F = V := funext fun r => (hFd r).deriv
  have hF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun r => (hFd r).differentiableAt, by rwa [hF']⟩
  have hW : ContDiffOn ℝ ∞ W (Ioi a) :=
    hu.snd.contDiffOn.inv (fun r hr => (hode r hr).2.2.1.ne')
  have hp (r : ℝ) (hr : r ∈ Ioi a) : HasDerivAt p (Phase.field H (u r)).1 r :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hode r hr).1
  have hw (r : ℝ) (hr : r ∈ Ioi a) : HasDerivAt w (Phase.field H (u r)).2 r :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (hode r hr).1
  have hWd (r : ℝ) (hr : r ∈ Ioi a) : HasDerivAt W (p r) r := by
    have hn : w r ≠ 0 := (hode r hr).2.2.1.ne'
    have h := (hw r hr).inv hn
    change HasDerivAt W (-(-p r * w r ^ 2) / w r ^ 2) r at h
    simpa only [neg_mul, neg_neg, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] using h
  refine ⟨W, F, hW, hF, fun _ => rfl, by simp [F], fun r => (hFd r).deriv, ?_⟩
  intro r hr
  have hpr := hp r hr
  have hwr := hw r hr
  have hn : w r ≠ 0 := (hode r hr).2.2.1.ne'
  have he : deriv W =ᶠ[𝓝 r] p := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with z hz
    exact (hWd z hz).deriv
  have hDr := Phase.hasDerivAt_drift (p := p) (w := w) hH hpr hwr
  have hVd := (((hpr.const_mul 3).mul hwr).sub hDr).deriv
  have hdd : deriv (deriv F) r = 3 * (Phase.field H (u r)).1 * w r := by
    rw [hF']
    exact hVd.trans (by dsimp [p, w, Phase.field]; ring)
  have hs := Phase.drift_sq hH (p r) (w r)
  have hident : (Phase.field H (u r)).1 =
      (2 + (p r) ^ 2) * w r - Phase.drift H (p r) (w r) * p r := rfl
  have hww : W r = (w r)⁻¹ := rfl
  constructor
  · exact inv_pos.mpr (hode r hr).2.2.1
  · rw [he.eq_of_nhds]
    exact (hode r hr).2.1
  · rw [he.deriv_eq, hpr.deriv]
    exact (hode r hr).2.2.2
  · rw [hdd, he.deriv_eq, hpr.deriv, hww, div_inv_eq_mul]
  · rw [hF', he.eq_of_nhds, he.deriv_eq, hpr.deriv, hident, hww]
    dsimp only [V]
    field_simp [hn]
    ring
  · rw [hdd, hF', he.eq_of_nhds, hident, hww, div_inv_eq_mul]
    dsimp only [V]
    linear_combination -hs

end BryantFour
