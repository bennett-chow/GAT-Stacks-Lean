/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.GermRegistration
import RicciFlow.Analysis.Elliptic.AdjustedAxis

/-! # Rescaling a normal disk without changing its center or test class -/

open Filter Complex
open scoped Topology ContDiff

namespace Real

variable {E I Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {D : I → LeviMean Y} {y : Y} {f : Y → ℝ} {F : ℂ → ℝ}

/-- Dilate the parameter of the registered disk. This preserves the
harmonic change of primitive as well as the Cauchy–Riemann equation. -/
theorem HasRegisteredGerm.dilate (germ : HasRegisteredGerm E D y f F) (r : ℝ) :
    HasRegisteredGerm E D y f (fun z => F (r • z)) := by
  obtain ⟨J, O, L, z, a, b, χ, γ, H, ν, disks, ca, rep, cχ, center, cg, ch, hp, hi, near⟩ := germ
  have smooth : ContDiff ℝ ∞ (fun w : ℂ => r • w) := by fun_prop
  have scale : Tendsto (fun w : ℂ => r • w) (𝓝 0) (𝓝 0) := by
    simpa using (smooth.continuous.tendsto 0)
  refine ⟨J, O, L, z, a, b, (fun w => χ (r • w)), (fun w => γ (r • w)),
    (fun w => H (r • w)), ν, disks, ca, rep, cχ.comp smooth.continuous,
    by simpa using center, cg.comp smooth, ch.comp smooth, hp, hi, ?_⟩
  filter_upwards [scale.eventually near] with w hw
  obtain ⟨mem, coord, cr, harm, value⟩ := hw
  refine ⟨mem, coord, ?_, ?_, value⟩
  · rw [fderiv_comp_smul, _root_.smul_apply, _root_.smul_apply, cr, map_smul]
  have eq : (fun z : ℂ => H (r • z)) = fun z => H (r * z) := by
    funext t
    rw [← real_smul]
  rw [real_smul] at harm
  rw [eq, diskLevi_scale ch, harm, mul_zero]

/-- On an axis with initial speed one, the two terms of the adjusted
primitive are rescaled by the same change of parameter. -/
theorem HasRegisteredGerm.adjusted_dilate
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → ℝ} {u v : V} {c : ℝ} {φ : ℂ → ℂ}
    (germ : HasRegisteredGerm E D y f (adjustedAxis A u v 1 c φ)) (r : ℝ) :
    HasRegisteredGerm E D y f (adjustedAxis A u v r c (fun z => φ (r • z))) := by
  have same : adjustedAxis A u v r c (fun z => φ (r • z)) =
      fun z => adjustedAxis A u v 1 c φ (r • z) := by
    funext z
    simp [adjustedAxis, real_smul]
  rw [same]
  exact germ.dilate r

end Real
