/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! # A finite initial Gaussian normalization on a compact physical slice -/
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- Every fixed positive radius has a positive uniform ball mass on a compact
metric space with a finite measure positive on nonempty open sets. This is only
a finite starting normalization; it asserts no scale-uniform noncollapsing. -/
theorem exists_uniform_positive_ball_measure
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {r : ℝ} (hr : 0 < r) : ∃ c, 0 < c ∧ ∀ x, c ≤ μ.real (Metric.ball x r) := by
  classical
  have hhalf : 0 < r / 2 := half_pos hr
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x (r / 2)) (fun _ => Metric.isOpen_ball)
    (by intro x _; exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self hhalf⟩)
  have hpos (x : X) : 0 < μ.real (Metric.ball x (r / 2)) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero μ
      ⟨x, Metric.mem_ball_self hhalf⟩) (by finiteness)
  have hfinite (F : Finset X) : ∃ c, 0 < c ∧ ∀ x ∈ F,
      c ≤ μ.real (Metric.ball x (r / 2)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert x F hx ih =>
      obtain ⟨c, hc, hbound⟩ := ih
      refine ⟨min c (μ.real (Metric.ball x (r / 2))), lt_min hc (hpos x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound y hy)
  obtain ⟨c, hc, hbound⟩ := hfinite T
  refine ⟨c, hc, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  have hsub : Metric.ball y (r / 2) ⊆ Metric.ball x r := by
    intro z hz
    have hzx := dist_triangle z y x
    have hxy' : dist y x < r / 2 := by simpa only [Metric.mem_ball, dist_comm] using hxy
    have hzy : dist z y < r / 2 := hz
    change dist z x < r
    linarith
  exact (hbound y hy).trans (measureReal_mono hsub)

end RicciFlow.VolumeDichotomy
