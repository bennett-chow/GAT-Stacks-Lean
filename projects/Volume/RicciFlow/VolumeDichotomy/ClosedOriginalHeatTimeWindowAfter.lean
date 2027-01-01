/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalChartTimeWindows

/-! # Rational estimation bands separated from the earlier heat test -/
noncomputable section
open Set Bamler Bamler.MetricFlow
namespace RicciFlow.VolumeDichotomy
universe u

/-- The same countable chart refinement covers every later slice with its
entire outer estimation interval strictly above the given earlier slice. -/
theorem exists_originalChartTimeWindow_after {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (x : φ.Carrier) {s t h : ℝ} (hst : s < t) (ht : t ∈ interior φ.times) (hth : t < h) :
    ∃ v : OriginalChartTimeWindow φ h, s < (v.outerLeft : ℝ) ∧
      t ∈ Ioo (v.left : ℝ) (v.right : ℝ) := by
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨l₀,hal,hl₀⟩ := exists_rat_btwn (max_lt hab.1 hst)
  obtain ⟨l,h₁,hl⟩ := exists_rat_btwn hl₀
  obtain ⟨r₀,hr₀,hb⟩ := exists_rat_btwn (lt_min hab.2 hth)
  obtain ⟨r,hr,h₂⟩ := exists_rat_btwn hr₀
  exact ⟨⟨l₀, l, r, r₀, ⟨x⟩, ⟨h₁, hl.trans hr₀⟩, ⟨hl₀.trans hr,h₂⟩, hl.trans hr,
    hb.trans_le (min_le_right _ _), fun _ hy => hsub
      ⟨(le_max_left _ _).trans_lt (hal.trans hy.1), hy.2.trans (hb.trans_le (min_le_left _ _))⟩⟩,
    (le_max_right _ _).trans_lt hal, hl, hr⟩

end RicciFlow.VolumeDichotomy
