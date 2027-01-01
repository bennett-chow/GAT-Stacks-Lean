/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousDistanceExpansionChoices
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansionBudgetsAllDimensions

/-! # Global continuous positive distance choices in every dimension -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace RicciFlow.Bamler.Structure

/-- Continuous global positive choices dominating the actual distance coefficient and threshold. -/
theorem exists_continuous_distanceExpansion_choices_all_dimensions (n : ℕ) :
    ∃ C δ : C({z : ℝ × ℝ × ℝ // 0 < z.2.2}, ℝ),
      ∀ z, 0 < C z ∧ 0 < δ z ∧
        distanceExpansionBound n z.1.1 z.1.2.1 z.1.2.2 ≤ C z ∧
        δ z ≤ explicitDistanceExpansionThreshold n z.1.1 z.1.2.1 z.1.2.2 := by
  let X := {z : ℝ × ℝ × ℝ // 0 < z.2.2}
  have ho : IsOpen {z : ℝ × ℝ × ℝ | 0 < z.2.2} :=
    isOpen_lt continuous_const continuous_snd.snd
  let : LocallyCompactSpace X := ho.locallyCompactSpace
  apply TopologicalSpace.exists_continuous_pos_bounds_of_local_bounds
  intro x
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hB : IsCompact (Subtype.val '' K : Set (ℝ × ℝ × ℝ)) :=
    hK.image continuous_subtype_val
  have hpos : (Subtype.val '' K : Set (ℝ × ℝ × ℝ)) ⊆ {z | 0 < z.2.2} := by
    rintro z ⟨y, _, rfl⟩
    exact y.2
  obtain ⟨C, _, hC⟩ := exists_uniform_distanceExpansionBound_on_isCompact_all_dimensions n hB hpos
  obtain ⟨δ, hδ, hd⟩ :=
    exists_uniform_explicitDistanceExpansionThreshold_on_isCompact_all_dimensions n hB hpos
  refine ⟨C, δ, hδ, ?_⟩
  filter_upwards [hxK] with y hy
  exact ⟨hC y.1 ⟨y, hy, rfl⟩, hd y.1 ⟨y, hy, rfl⟩⟩

end RicciFlow.Bamler.Structure
