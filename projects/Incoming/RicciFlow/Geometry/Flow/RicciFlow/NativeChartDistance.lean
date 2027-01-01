/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePatchSum

/-! # The actual bounded distance in a regular chart -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Use the original distance to a completion pole on the regular
chart, extended by zero. Its bound is derived from compactness. -/
def nativeChartDistanceContract : Prop :=
  ∀ {A W : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [PseudoMetricSpace W] [CompactSpace (Completion W)] (S : Set A) (F : A → W),
    IsOpen S → ContinuousOn F S → ∀ z : Completion W,
      let u := S.indicator (fun x => dist z (F x : Completion W))
      Measurable u ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ x, |u x| ≤ M) ∧
        ∀ x ∈ S, u x = dist z (F x : Completion W)

/-- Continuity is needed only on the regular chart. The
completion supplies the global bound even at singular poles. -/
theorem native_chart_distance : nativeChartDistanceContract := by
  classical
  intro A W _ _ _ _ _ S F ho hf z u
  have hd : Continuous (fun x : Completion W => dist z x) :=
    continuous_const.dist continuous_id
  have hc : ContinuousOn (fun x => dist z (F x : Completion W)) S :=
    hd.comp_continuousOn ((Completion.continuous_coe W).comp_continuousOn hf)
  refine ⟨hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) ho.measurableSet,
    ?_, fun x hx => indicator_of_mem hx _⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  unfold u
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← Real.norm_eq_abs]
    exact (hM _ (mem_univ _)).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, abs_zero]
    exact le_max_right _ _

end DifferentialGeometry.PDE.RicciFlow
end
