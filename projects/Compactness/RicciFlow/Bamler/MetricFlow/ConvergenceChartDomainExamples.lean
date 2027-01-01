/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain
import RicciFlow.Bamler.MetricFlow.ConvergenceWithinExamples
import RicciFlow.Bamler.MetricFlow.LocalLimitToolsExamples
import RicciFlow.Bamler.MetricFlow.ChartRealizationExamples

/-!
# Checks of the subsequence principles of lane DOU

Non-vacuity checks for `ConvergenceChartDomain` (supporting results for S-L9's
`domain_of_uniform`, Definition 9.20 and Theorem 9.21 below `sup I^∞`):

- `pos_liminf_const_one`: `pos_liminf_of_forall_subseq` on the constant sequence `1`.
- `collapse_alternating_of_forall_subseq`: `pointConvergesWithin_of_forall_subseq` on an actual
  metric flow, the real instantaneous-collapse flow in its trivial correspondence
  (`ConvergenceWithinExamples`): the alternating points converge within the correspondence
  (journal Definition 6.10) because every subsequence does, although they converge in `ℝ` to no
  point.
- `sphere_sliceVolume_sliceBall_pos`: `sliceVolume_sliceBall_pos` on the regular part of the
  shrinking round sphere, where the volume is also bounded above by the Riemannian ball's
  (`sliceVolume_sliceBall_le_sphereFlow`).
- `gauss_not_isLeast`: `Setting.not_isLeast` on the constant Gaussian sequence over `(-1, 0]`
  (`LocalLimitToolsExamples.gauss_setting`), a genuine instance of the setting of Section 9.4.

No instance of `UniformChartAt` or of Definition 9.20 with nonempty witness data is constructed:
a genuine atlas member needs lane L7, and no point of smooth convergence is constructed in the
library (the A0a examples explain why even the constant one-point sequence is out of reach).
-/

open Set Filter
open Bamler.SmoothFlow.ShrinkingRoundSphere (sphereFlow nontrivial_Iio_zero compatible_sphereFlow)
open scoped ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.ConvergenceChartDomainExamples

/-- `pos_liminf_of_forall_subseq` on the constant sequence `1`: every further subsequence has
`liminf = 1 > 0` (the `volume` clause of Definition 9.20; S-L9's B7 toward Theorem 9.21, below
`sup I^∞`, V-9). -/
theorem pos_liminf_const_one : 0 < liminf (fun _ : ℕ => (1 : ℝ≥0∞)) atTop :=
  pos_liminf_of_forall_subseq fun _ _ => ⟨id, strictMono_id, by simp⟩

/-- **`pointConvergesWithin_of_forall_subseq` on an actual metric flow**: the points of the real
instantaneous-collapse flow alternating between `0` and `1` at the final time converge within the
trivial correspondence (journal Definition 6.10) to any point `c`, from the convergence of every
subsequence of them (the reindexed trivial correspondence is the trivial correspondence). The
`converges` clause of Definition 9.20 in S-L9's B7 toward Theorem 9.21 (below `sup I^∞`, V-9). -/
theorem collapse_alternating_of_forall_subseq (c : ℝ) :
    (MetricFlow.Correspondence.constant (MetricFlow.instantCollapse (Iic (0 : ℝ)) ℝ 0)
      (Option ℕ)).PointConvergesWithin (fun _ => MetricFlow.finalTime)
      (fun o => o.elim c MetricFlow.alternating) (Iio 0) :=
  pointConvergesWithin_of_forall_subseq fun σ _ =>
    ⟨id, strictMono_id, MetricFlow.collapse_pointConvergesWithin 0
      (fun o => (o.map (σ ∘ id)).elim c MetricFlow.alternating)⟩

/-- `sliceVolume_sliceBall_pos` on an actual Ricci flow spacetime, the regular part of the
shrinking round sphere (every point is regular there, `regularPart_sphereFlow`): its slice balls of
positive radius have positive volume, the floor of the `volume` clause of Definition 9.20 (S-L9's
B7 toward Theorem 9.21, below `sup I^∞`, V-9). -/
theorem sphere_sliceVolume_sliceBall_pos (x : sphereFlow.regularPart) {r : ℝ} (hr : 0 < r) :
    0 < (sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
        compatible_sphereFlow).sliceVolume ((x : sphereFlow.SpaceTime).time : ℝ)
        ((sphereFlow.regularPartSpacetime ordConnected_Iio nontrivial_Iio_zero
          compatible_sphereFlow).sliceBall x r) :=
  sliceVolume_sliceBall_pos _ x hr

/-- `Setting.not_isLeast` on a genuine instance of the setting of Section 9.4: the constant
Gaussian sequence over `(-1, 0]` has no initial time, so `R*` (Definition 9.20) is bounded only
above, by `sup I^∞` (V-9; S-L9's B7 toward Theorem 9.21). -/
theorem gauss_not_isLeast (n : ℕ) (m : ℝ) : ¬ IsLeast (Ioc (-1 : ℝ) 0) m :=
  Setting.not_isLeast (LocalLimitToolsExamples.gauss_setting n) none m

end Bamler.MetricFlow.SmoothConvergence.ConvergenceChartDomainExamples
