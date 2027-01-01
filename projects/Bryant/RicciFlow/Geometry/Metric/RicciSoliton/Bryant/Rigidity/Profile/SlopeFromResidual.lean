/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Reference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The unscaled slope limit follows from the scalar equation

Multiplication of the slope by the positive integrating factor
`exp (-(2/3) log (1-F))` cancels its quadratic Riccati term. The remaining linear
equation has asymptotic damping one. In particular normal Ricci decay need not
be supplied separately to select the phase of the end.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- Any scalar tending to zero with vanishing Bryant residual has vanishing slope. -/
theorem slope_zero_of_scalarResidual {F : ℝ → ℝ} {S : ℝ}
    (hs : ContDiffOn ℝ 2 F (Ioi S)) (h₀ : Tendsto F atTop (𝓝 0))
    (he : Tendsto (fun t => scalarResidual (F t) (deriv F t) (deriv (deriv F) t)) atTop (𝓝 0)) :
    Tendsto (deriv F) atTop (𝓝 0) := by
  let W := fun t => Real.exp (-(2 / 3 : ℝ) * Real.log (1 - F t))
  let a := fun t => (1 + (2 / 3 : ℝ) * F t) / (1 - F t)
  let e := fun t => W t / (1 - F t) *
    (scalarResidual (F t) (deriv F t) (deriv (deriv F) t) - (2 / 3 : ℝ) * F t ^ 2)
  let u := fun t => W t * deriv F t
  have hden : Tendsto (fun t => 1 - F t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h₀
  have hW : Tendsto W atTop (𝓝 1) := by
    simpa [W] using (((hden.log one_ne_zero).const_mul (-(2 / 3 : ℝ))).rexp)
  have hA : Tendsto a atTop (𝓝 1) := by
    simpa [a, Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add (h₀.const_mul (2 / 3 : ℝ))).div hden one_ne_zero
  have hE : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (hW.div hden one_ne_zero).mul (he.sub ((h₀.pow 2).const_mul (2 / 3 : ℝ)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop S).and
    ((h₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (hA.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))))
  have hds : ContDiffOn ℝ 1 (deriv F) (Ioi S) := hs.deriv_of_isOpen isOpen_Ioi (by decide)
  have hu : Tendsto u atTop (𝓝 0) := by
    apply ODEComparison.tendsto_zero_of_uniform_damping (T := T) (a := a) (b := e)
      (by norm_num : 0 < (1 / 2 : ℝ)) _ (fun t ht => (hT t ht).2.2.le) hE
    intro t ht
    have hp := hT t ht
    have hder := (hs.contDiffAt (Ioi_mem_nhds hp.1)).differentiableAt (by decide) |>.hasDerivAt
    have hder' := (hds.contDiffAt (Ioi_mem_nhds hp.1)).differentiableAt (by decide) |>.hasDerivAt
    have hn : 1 - F t ≠ 0 := (sub_pos.mpr hp.2.1).ne'
    have hd := ((((hder.const_sub 1).log hn).const_mul (-(2 / 3 : ℝ))).exp).mul hder'
    apply hd.congr_deriv
    dsimp only [u, W, a, e, scalarResidual]
    field_simp [hn]
    ring
  apply (by simpa [Pi.div_def] using hu.div hW one_ne_zero :
    Tendsto (fun t => u t / W t) atTop (𝓝 0)).congr
  intro t
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

end BryantBlueprint
