/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeFixedOverlap

/-! # Pushforward on a local chart ball -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A chart ball gives its own finite measure and an exact
integral formula, even when the inverse chart is only measurable
relative to its genuine target. -/
def nativeFixedChartMeasureContract : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (c : OpenPartialHomeomorph M E) (x : E) (r : ℝ),
    Metric.ball x r ⊆ c.target →
    let μ := Measure.map c.symm (ρ.restrict (Metric.ball x r))
    IsFiniteMeasure μ ∧
      (∀ V : Set M, IsOpen V → (c.symm '' Metric.ball x r ∩ V).Nonempty → 0 < μ.real V) ∧
      (∀ f : M → ℝ, Continuous f →
        (∫ y, f y ∂μ) = ∫ z in Metric.ball x r, f (c.symm z) ∂ρ)

/-- Only continuity on the coordinate target enters this construction. -/
theorem native_fixed_chart_measure : nativeFixedChartMeasureContract := by
  intro E M _ _ _ _ _ _ _ ρ _ c x r h
  have ha : AEMeasurable c.symm (ρ.restrict (Metric.ball x r)) :=
    (c.continuousOn_symm.mono h).aemeasurable measurableSet_ball
  have ht : IsFiniteMeasure (ρ.restrict (Metric.ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ⟨by infer_instance, ?_, fun f hf => integral_map ha hf.aestronglyMeasurable⟩
  rintro V hv ⟨y, ⟨z, hz, rfl⟩, hy⟩
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [Measure.map_apply_of_aemeasurable ha hv.measurableSet,
    Measure.restrict_apply' measurableSet_ball]
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds _ (x := z)
  have hn := (c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (h hz)))
  exact inter_mem (hn (hv.mem_nhds hy)) (Metric.isOpen_ball.mem_nhds hz)

end DifferentialGeometry.PDE.RicciFlow
end
