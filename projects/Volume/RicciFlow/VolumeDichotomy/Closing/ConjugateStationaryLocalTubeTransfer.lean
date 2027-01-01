/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Local spatial tube bounds suffice after clipping the actual deleted set -/

noncomputable section
open Set Metric MeasureTheory
namespace RicciFlow.VolumeDichotomy.Closing
variable {X : Type*} [PseudoMetricSpace X]

/-- Clipping a deleted set to the compact spatial window only enlarges its
`r`-tube inside the prescribed larger spatial ball. -/
theorem clipped_thickening_subset_local_tube (S : Set X) (c : X)
    {r Ri Ro : ℝ} (margin : r + Ri ≤ Ro) :
    thickening r (S ∩ closedBall c Ri) ⊆ thickening r S ∩ ball c Ro := by
  intro x hx
  obtain ⟨z, hz, near⟩ := mem_thickening_iff.mp hx
  refine ⟨mem_thickening_iff.mpr ⟨z, hz.1, near⟩, ?_⟩
  have inside : dist z c ≤ Ri := hz.2
  exact (dist_triangle x z c).trans_lt (by linarith)

/-- This transfers the literal local-volume estimate for the same measure.
It neither assumes a global finite tube for an unbounded singular set nor
compares ordinary volume with a kernel law. -/
theorem cubic_tubes_of_local_tubes_after_clipping
    [MeasurableSpace X] (μ : Measure X) (S : Set X) (c : X)
    {C δ Ri Ro : ℝ} (margin : Ri + δ ≤ Ro)
    (tube : ∀ r, 0 < r → r < δ → μ (thickening r S ∩ ball c Ro) < ⊤ ∧
      μ.real (thickening r S ∩ ball c Ro) ≤ C * r ^ 3) :
    ∀ r, 0 < r → r < δ → μ (thickening r (S ∩ closedBall c Ri)) < ⊤ ∧
      μ.real (thickening r (S ∩ closedBall c Ri)) ≤ C * r ^ 3 := by
  intro r hr hsmall
  obtain ⟨finite, bound⟩ := tube r hr hsmall
  have inclusion := clipped_thickening_subset_local_tube S c
    (show r + Ri ≤ Ro by linarith)
  have mass : μ (thickening r (S ∩ closedBall c Ri)) ≤
      μ (thickening r S ∩ ball c Ro) := measure_mono inclusion
  exact ⟨lt_of_le_of_lt mass finite,
    (ENNReal.toReal_mono finite.ne mass).trans bound⟩

/-- The actual regular complement in the smaller ball is unchanged by clipping. -/
theorem ball_sdiff_clipped_set_eq (S : Set X) (c : X) {R Ri : ℝ} (inside : R ≤ Ri) :
    ball c R \ (S ∩ closedBall c Ri) = ball c R \ S := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    intro hs
    exact hn ⟨hs, (mem_closedBall.mpr ((mem_ball.mp hx).le.trans inside))⟩
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun hs => hn hs.1⟩

end RicciFlow.VolumeDichotomy.Closing
