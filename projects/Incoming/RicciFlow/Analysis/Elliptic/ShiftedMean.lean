/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanPrimitive
import RicciFlow.Analysis.Elliptic.TranslationMargin

/-! # Translating the lifted test -/

open Filter Metric MeasureTheory Set
open scoped Topology

namespace Real

variable {Y E I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [NormedAddCommGroup E]

/-- Stability of the family of tests under small chart translations.
Only disks remaining in the larger region are translated. -/
structure HasTranslatedTests (D : I → LeviMean Y) (T : Y → E → Y)
    (z : Y → E) (O L : Set Y) : Prop where
  move : ∀ i, (D i).carrier ⊆ O → ∀ t : E, MapsTo (fun y => T y t) (D i).carrier L →
    AEMeasurable (fun y => T y t) (D i).μ ∧
    (∀ y ∈ (D i).carrier, z (T y t) = z y - t) ∧
    ∃ j, (D j).carrier ⊆ (fun y => T y t) '' (D i).carrier ∧
      (D j).center = T (D i).center t ∧ (D j).μ = (D i).μ.map (fun y => T y t)

variable [T2Space Y] [OpensMeasurableSpace Y] {D : I → LeviMean Y} {T : Y → E → Y}
  {z : Y → E} {O L : Set Y} {u a b : Y → ℝ} {F : E → ℝ} {r c : ℝ}

/-- Use the shifted disk in the original inequality. The correction
terms are evaluated on this disk and have already been absorbed into F. -/
theorem HasTranslatedTests.lift (h : HasTranslatedTests D T z O L)
    (primitive : ∀ j, (D j).carrier ⊆ L → (D j).Represents a b)
    (hu : ContinuousOn u L) (ha : ContinuousOn a L) (hb : ContinuousOn b L)
    (rep : ∀ y ∈ L, F (z y) = u y + a y - c * b y)
    {W : Set Y} (hw : W ⊆ L) (test : ∀ j, (D j).carrier ⊆ W → (D j).Tests c u)
    (i : I) (hi : (D i).carrier ⊆ O) {t : E}
    (move : MapsTo (fun y => T y t) (D i).carrier W) :
    F (z (D i).center - t) ≤ ∫ y, F (z y - t) ∂(D i).μ := by
  obtain ⟨hm, coord, j, image, center, push⟩ := h.move i hi t (move.mono_right hw)
  have sub := image.trans move.image_subset
  have big := sub.trans hw
  have lifted := ((primitive j big).tests_iff (hu.mono big) (ha.mono big)
    (hb.mono big)).mp (test j sub)
  have cont : ContinuousOn (fun y => u y + a y - c * b y) (D j).carrier :=
    ((hu.mono big).add (ha.mono big)).sub (continuousOn_const.mul (hb.mono big))
  have measurable := ((D j).integrable cont).aestronglyMeasurable
  rw [push] at measurable
  rw [center, push, integral_map hm measurable] at lifted
  have eq (y : Y) (hy : y ∈ (D i).carrier) :
      F (z y - t) = u (T y t) + a (T y t) - c * b (T y t) := by
    rw [← coord y hy, rep _ (hw (move hy))]
  rw [eq _ (D i).mem, integral_congr_ae ((D i).supported.mono eq)]
  exact lifted

/-- One neighborhood works for all the shifts to be averaged. -/
theorem HasTranslatedTests.local_lift (h : HasTranslatedTests D T z O L)
    (primitive : ∀ j, (D j).carrier ⊆ L → (D j).Represents a b)
    (hu : ContinuousOn u L) (ha : ContinuousOn a L) (hb : ContinuousOn b L)
    (rep : ∀ y ∈ L, F (z y) = u y + a y - c * b y)
    {x : Y} (ho : O ∈ 𝓝 x) (margin : HasTranslationMargin D T L u c r x) :
    ∃ V ∈ 𝓝 x, V ⊆ O ∧ ∀ i, (D i).carrier ⊆ V → ∀ t ∈ ball 0 r,
      F (z (D i).center - t) ≤ ∫ y, F (z y - t) ∂(D i).μ := by
  obtain ⟨V, hv, W, hw, test, move⟩ := margin
  refine ⟨V ∩ O, inter_mem hv ho, inter_subset_right, fun i hi t ht =>
    h.lift primitive hu ha hb rep hw test i (hi.trans inter_subset_right) ?_⟩
  exact fun y hy => move y (hi hy).1 t ht

end Real
