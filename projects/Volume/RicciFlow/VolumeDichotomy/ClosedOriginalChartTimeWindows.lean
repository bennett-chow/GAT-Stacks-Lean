/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import Mathlib.Tactic.DeriveCountable

/-! # Countable nested time intervals covering the original regular charts

A single countable refinement provides a smaller interval for every interior
point and a larger one for its parabolic estimates. Both intervals lie on
the same chart and strictly before the terminal time.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow
namespace RicciFlow.VolumeDichotomy
universe u

/-- Nested rational intervals in a regular chart, chosen before extracting
the sequence of signed splitting functions. -/
structure OriginalChartTimeWindow {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (h : ℝ) where
  outerLeft : ℚ
  left : ℚ
  right : ℚ
  outerRight : ℚ
  nonempty : Nonempty φ.Carrier
  left_mem : (left : ℝ) ∈ Ioo (outerLeft : ℝ) (outerRight : ℝ)
  right_mem : (right : ℝ) ∈ Ioo (outerLeft : ℝ) (outerRight : ℝ)
  ordered : (left : ℝ) < (right : ℝ)
  before_pole : (outerRight : ℝ) < h
  in_chart : Ioo (outerLeft : ℝ) (outerRight : ℝ) ⊆ φ.times
  deriving Countable

/-- The countable refinement covers every interior chart point before the
specified terminal time, including points arbitrarily near either edge. -/
theorem exists_originalChartTimeWindow {I : Set ℝ} {F : MetricFlow.{u} I} (φ : F.RegularChart)
    (x : φ.Carrier) {t h : ℝ} (ht : t ∈ interior φ.times) (hth : t < h) :
    ∃ v : OriginalChartTimeWindow φ h, t ∈ Ioo (v.left : ℝ) (v.right : ℝ) := by
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨l₀,hal,hl₀⟩ := exists_rat_btwn hab.1
  obtain ⟨l,h₁,hl⟩ := exists_rat_btwn hl₀
  obtain ⟨r₀,hr₀,hb⟩ := exists_rat_btwn (lt_min hab.2 hth)
  obtain ⟨r,hr,h₂⟩ := exists_rat_btwn hr₀
  exact ⟨⟨l₀, l, r, r₀, ⟨x⟩, ⟨h₁, hl.trans hr₀⟩, ⟨hl₀.trans hr,h₂⟩, hl.trans hr,
    hb.trans_le (min_le_right _ _), fun _ hy => hsub
      ⟨hal.trans hy.1, hy.2.trans (hb.trans_le (min_le_left _ _))⟩⟩, hl, hr⟩

end RicciFlow.VolumeDichotomy
