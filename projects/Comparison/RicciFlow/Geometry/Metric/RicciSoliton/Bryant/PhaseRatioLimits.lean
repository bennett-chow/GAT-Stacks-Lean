/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ScalarStability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseRatioEquations

/-! # Actual phase ratio limits from convergence of the first component

The first-component limit is an explicit remaining prerequisite. These theorems
prove new ratio limits from actual phase equations, without assuming the ratio
limits or claiming quantitative differentiated estimates.
-/
open Set Filter
open scoped Topology
namespace BryantPhase

/-- Actual uniform damping gives the first phase ratio limit once `X` tends to zero. -/
theorem first_ratio_tendsto_one {X Y : ℝ → ℝ} {T : ℝ}
    (hX : ∀ t ∈ Ici T, HasDerivAt X (field (X t, Y t)).1 t)
    (hY : ∀ t ∈ Ici T, HasDerivAt Y (field (X t, Y t)).2 t)
    (hne : ∀ t ∈ Ici T, Y t ≠ 0)
    (hlim : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun t => X t / Y t ^ 2) atTop (𝓝 1) := by
  have hb : Tendsto (fun t => 2 * X t * (1 - X t)) atTop (𝓝 0) := by
    simpa using (hlim.const_mul 2).mul (tendsto_const_nhds.sub hlim)
  have hz := ODEComparison.tendsto_zero_of_uniform_damping
    (T := T) (α := 1 / 2) (a := fun t => 1 - 2 * X t + 2 * X t ^ 2)
    (b := fun t => 2 * X t * (1 - X t))
    (u := fun t => X t / Y t ^ 2 - 1) (by norm_num)
    (fun t ht => hasDerivAt_first_ratio_error (hX t ht) (hY t ht) (hne t ht))
    (fun t _ => first_ratio_coefficient_lower (X t)) hb
  simpa only [sub_add_cancel, zero_add] using hz.add_const 1

/-- A second actual stable scalar equation gives the next phase ratio coefficient. -/
theorem second_ratio_tendsto_two {X Y : ℝ → ℝ} {T : ℝ}
    (hX : ∀ t ∈ Ici T, HasDerivAt X (field (X t, Y t)).1 t)
    (hY : ∀ t ∈ Ici T, HasDerivAt Y (field (X t, Y t)).2 t)
    (hne : ∀ t ∈ Ici T, Y t ≠ 0)
    (hlim : Tendsto X atTop (𝓝 0)) :
    Tendsto (fun t => (X t - Y t ^ 2) / Y t ^ 4) atTop (𝓝 2) := by
  have hz := first_ratio_tendsto_one hX hY hne hlim
  have ha : Tendsto (fun t => 1 - 4 * X t + 6 * X t ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (hlim.const_mul 4)).add ((hlim.pow 2).const_mul 6)
  have hb : Tendsto (fun t => (X t / Y t ^ 2) * (2 - 2 * X t) -
      2 * (1 - 4 * X t + 6 * X t ^ 2)) atTop (𝓝 0) := by
    simpa using
      (hz.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub (hlim.const_mul 2))).sub (ha.const_mul 2)
  have hw := ODEComparison.tendsto_zero_of_uniform_damping
    (T := T) (α := 1 / 3) (a := fun t => 1 - 4 * X t + 6 * X t ^ 2)
    (b := fun t => (X t / Y t ^ 2) * (2 - 2 * X t) -
      2 * (1 - 4 * X t + 6 * X t ^ 2))
    (u := fun t => (X t - Y t ^ 2) / Y t ^ 4 - 2) (by norm_num)
    (fun t ht => ?_) (fun t _ => second_ratio_coefficient_lower (X t)) hb
  · simpa only [sub_add_cancel, zero_add] using hw.add_const 2
  convert (hasDerivAt_second_ratio (hX t ht) (hY t ht) (hne t ht)).sub_const 2 using 1
  ring

end BryantPhase
