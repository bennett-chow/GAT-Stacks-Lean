/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Recognition.CompactLink
import RicciFlow.CheegerNaber2015.Stratification.OriginalBasedCenters

/-! From the quadratic radial law on a proper limit to based cone charts on the original spaces. -/

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace Metric

/-- A proper pointed limit with the quadratic radial law supplies centered compact-link charts
on every sufficiently late original unit ball, with any prescribed error. -/
theorem TendstoPointedGromovHausdorff.eventually_hasBasedConeChart_of_dilations
    {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {Y : Type}
    [MetricSpace Y] [ProperSpace Y] {o : Y} (h : TendstoPointedGromovHausdorff M p o)
    (P : ConeDilations o) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, HasBasedConeChart 0 ε 1 (p i) := by
  let η := min (ε / 5) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε / 5 := min_le_left _ _
  filter_upwards [h.eventually_ballCorrespondence (by norm_num : (0 : ℝ) ≤ 2) hη] with i hi
  obtain ⟨f, hf⟩ := hi.some.symm.exists_based_ballMap zero_le_one (by norm_num) hη₁
    (by linarith) (fun x => ⟨P.radialPath x, P.dist_radialPath x⟩)
  let e := (SplitCone.zeroIsometry P.UnitLink).trans P.polarIsometry
  have he : e SplitCone.vertex = o := P.polarIsometry_vertex
  obtain ⟨g, hg⟩ := hf.changeSource e.symm (e.symm_apply_eq.mpr he.symm)
  apply hasBasedConeChart_of_small_link (f := g)
  exact hg.mono (by simpa using (show 5 * η ≤ ε by linarith))

end Metric
