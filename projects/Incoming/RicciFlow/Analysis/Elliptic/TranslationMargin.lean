/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # A common margin and a common radius for translated mean tests -/

open Set Filter Metric
open scoped Topology

namespace Real

variable {Y E I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [NormedAddCommGroup E]
  {D : I → LeviMean Y} {T : Y → E → Y} {L : Set Y} {u : Y → ℝ}
  {r c : ℝ} {x : Y}

/-- Near a point, every shift of size less than r lands inside a
single region of tests with margin c. The region may vary with the point. -/
def HasTranslationMargin (D : I → LeviMean Y) (T : Y → E → Y) (L : Set Y)
    (u : Y → ℝ) (c r : ℝ) (x : Y) : Prop :=
  ∃ V ∈ 𝓝 x, ∃ W ⊆ L, (∀ i, (D i).carrier ⊆ W → (D i).Tests c u) ∧
    ∀ y ∈ V, ∀ t ∈ ball 0 r, T y t ∈ W

/-- Both lower bounds can be decreased. -/
theorem HasTranslationMargin.mono (h : HasTranslationMargin D T L u c r x)
    {a b : ℝ} (ha : a ≤ c) (hb : b ≤ r) : HasTranslationMargin D T L u a b x := by
  obtain ⟨V, hv, W, hw, test, move⟩ := h
  exact ⟨V, hv, W, hw, fun i hi => (test i hi).mono ha,
    fun y hy t ht => move y hy t (ball_subset_ball hb ht)⟩

/-- Joint continuity at the zero shift leaves room to move an entire
small carrier. The estimate holds throughout a neighborhood of x. -/
theorem HasStrictMeans.translation (h : HasStrictMeans D x u)
    (inside : L ∈ 𝓝 x)
    (shift : Tendsto (fun p : Y × E => T p.1 p.2) (𝓝 (x, 0)) (𝓝 x)) :
    ∃ V ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z ∈ V, HasTranslationMargin D T L u c r z := by
  obtain ⟨a, ha, W, hw, _, test⟩ := h
  obtain ⟨V, hv, B, hb, sub⟩ := mem_nhds_prod_iff.mp (shift (inter_mem inside hw))
  obtain ⟨s, hs, ball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨interior V, interior_mem_nhds.mpr hv, a, ha, s, hs, fun z hz =>
    ⟨V, mem_interior_iff_mem_nhds.mp hz, L ∩ W, inter_subset_left,
      fun i hi => test i (hi.trans inter_subset_right), ?_⟩⟩
  exact fun y hy t ht => sub (show (y, t) ∈ V ×ˢ B from ⟨hy, ball ht⟩)

/-- Compactness gives two uniform positive numbers. It does not
require that every test on the compact set fit into one chart. -/
theorem uniform_translation_margin {K : Set Y} (hk : IsCompact K)
    (strict : ∀ x ∈ K, HasStrictMeans D x u) (inside : ∀ x ∈ K, L ∈ 𝓝 x)
    (shift : ∀ x ∈ K, Tendsto (fun p : Y × E => T p.1 p.2) (𝓝 (x, 0)) (𝓝 x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, HasTranslationMargin D T L u c r x := by
  refine hk.induction_on ⟨1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro A B sub ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b, hb, fun x hx => h x (sub hx)⟩
  · rintro A B ⟨a, ha, b, hb, h⟩ ⟨d, hd, e, he, g⟩
    refine ⟨min a d, lt_min ha hd, min b e, lt_min hb he, ?_⟩
    rintro x (hx | hx)
    · exact (h x hx).mono (min_le_left _ _) (min_le_left _ _)
    · exact (g x hx).mono (min_le_right _ _) (min_le_right _ _)
  · intro x hx
    obtain ⟨V, hv, h⟩ := (strict x hx).translation (inside x hx) (shift x hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, h⟩

end Real
