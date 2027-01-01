/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashPotentialLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Sampling a uniform shrinking-age source estimate at a fixed limit slice

The source terminal time may move. Uniformity before the age parameter is
what allows the actual age sqrt(T_i-s), rather than a fixed source age.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- The same uniform source floor applies at a prescribed earlier physical
slice when the source terminal times converge. -/
theorem eventually_potential_floor_at_fixed_slice
    (K : ℕ → ℝ → ℝ) (T : ℕ → ℝ) {t s n C : ℝ}
    (hT : Tendsto T atTop (𝓝 t)) (hs : s < t) (hgap : t - s < 1 / 4)
    (hfloor : ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2),
      -C ≤ -Real.log (K i (T i - ρ ^ 2)) -
        n / 2 * Real.log (4 * Real.pi * ρ ^ 2)) :
    ∀ᶠ i in atTop, -C ≤ -Real.log (K i s) -
      n / 2 * Real.log (4 * Real.pi * (T i - s)) := by
  have hage := (hT.sub_const s).eventually
    (Ioo_mem_nhds (sub_pos.mpr hs) hgap)
  filter_upwards [hfloor, hage] with i hi hiage
  let ρ := Real.sqrt (T i - s)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hiage.1
  have hρsq : ρ ^ 2 = T i - s := Real.sq_sqrt hiage.1.le
  have hρle : ρ ≤ 1 / 2 := by nlinarith [hiage.2]
  have h := hi ρ ⟨hρ, hρle⟩
  simpa only [hρsq, sub_sub_cancel] using h

/-- The actual kernel limit inherits the uniform-age floor at one earlier
slice, including zero-density values. -/
theorem potential_floor_at_fixed_slice_of_uniform_source_ages
    (K : ℕ → ℝ → ℝ) (T : ℕ → ℝ) {t s k n C : ℝ}
    (hT : Tendsto T atTop (𝓝 t)) (hs : s < t) (hgap : t - s < 1 / 4)
    (hK : Tendsto (fun i => K i s) atTop (𝓝 k)) (hC : 0 ≤ C)
    (hn : 0 ≤ n) (hsmall : 4 * Real.pi * (t - s) ≤ 1)
    (hfloor : ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2),
      -C ≤ -Real.log (K i (T i - ρ ^ 2)) -
        n / 2 * Real.log (4 * Real.pi * ρ ^ 2)) :
    -C ≤ -Real.log k - n / 2 * Real.log (4 * Real.pi * (t - s)) := by
  have hpos : 0 < 4 * Real.pi * (t - s) := by positivity
  apply kernelPotential_floor_of_pointwise_limit hK
    (tendsto_const_nhds.mul (((tendsto_const_nhds.mul
      (hT.sub_const s)).log hpos.ne'))) hC
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos hpos.le hsmall)
  · exact eventually_potential_floor_at_fixed_slice K T hT hs hgap hfloor

end RicciFlow.VolumeDichotomy.Closing
