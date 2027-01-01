/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Semicontinuity.Michael

/-! # Continuous positive thresholds for monotone validity conditions -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Real

/-- Positive validity thresholds can be chosen continuously when validity is inherited
by smaller budgets and smaller positive thresholds. No regularity of pointwise choices is needed. -/
theorem exists_continuous_pos_threshold_of_antitone
    (P : ℝ → ℝ → Prop)
    (hbudget : ∀ {Y Z d : ℝ}, Y ≤ Z → P Z d → P Y d)
    (hsmall : ∀ {Y d e : ℝ}, 0 < d → d ≤ e → P Y e → P Y d)
    (hexists : ∀ Y : ℝ, ∃ d : ℝ, 0 < d ∧ P Y d) :
    ∃ δ : C(ℝ, ℝ), ∀ Y : ℝ, δ Y ∈ Ioo (0 : ℝ) 1 ∧ P Y (δ Y) := by
  let F : ℝ → Set ℝ := fun Y => {d | 0 < d ∧ d < 1 ∧ ∃ Z, Y < Z ∧ P Z d}
  have hopen : HasOpenLowerSections F := by
    apply hasOpenLowerSections_iff_isOpen.mpr
    intro d
    apply isOpen_iff_mem_nhds.mpr
    rintro Y ⟨hd, hd1, Z, hYZ, hP⟩
    filter_upwards [Iio_mem_nhds hYZ] with Y' hY'
    exact ⟨hd, hd1, Z, hY', hP⟩
  have hnonempty (Y : ℝ) : (F Y).Nonempty := by
    obtain ⟨d, hd, hP⟩ := hexists (Y + 1)
    have he : 0 < min d (1 / 2) := lt_min hd (by norm_num)
    exact ⟨min d (1 / 2), he, (min_le_right _ _).trans_lt (by norm_num),
      Y + 1, lt_add_one Y, hsmall he (min_le_left _ _) hP⟩
  have hconvex (Y : ℝ) : Convex ℝ (F Y) := by
    apply Set.OrdConnected.convex
    constructor
    intro d hd e he t ht
    exact ⟨hd.1.trans_le ht.1, ht.2.trans_lt he.2.1,
      he.2.2.choose, he.2.2.choose_spec.1,
      hsmall (hd.1.trans_le ht.1) ht.2 he.2.2.choose_spec.2⟩
  obtain ⟨δ, hδcont, hδ⟩ := hopen.exists_continuous_selection hnonempty hconvex
  refine ⟨⟨δ, hδcont⟩, fun Y => ?_⟩
  obtain ⟨hd, hd1, Z, hYZ, hP⟩ := hδ Y
  exact ⟨⟨hd, hd1⟩, hbudget hYZ.le hP⟩

end Real
