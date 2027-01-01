/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatOnAllPointsOfMetricChart
import RicciFlow.Bamler.MetricFlow.HeatTopology

/-! # Arbitrary bounded heat flows on a prescribed metric chart across its deleted set -/
noncomputable section
open Set Metric MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev Coord := Fin (Module.finrank ℝ V)

/-- The bounded forward heat-flow test of a regular chart extends across a cubic
spatial deletion. Boundedness is imposed on the actual metric-flow solution. Its
earlier slice gives continuity for the same values, even on the deleted set. -/
theorem bounded_metric_heat_flow_classical_across_chart_deletion
    {J : Set ℝ} (F : MetricFlow J) (left : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (u : F.HeatFlow) (bound : ∃ C : ℝ, ∀ t x, |u.value t x| ≤ C)
    {Ω : Set (ℝ × V)} (op : IsOpen Ω) (time : ∀ z ∈ Ω, z.1 ∈ J)
    (j : ∀ t : J, V → F.Slice t)
    (slice : ∀ t : J, ContinuousOn (j t) (Prod.mk (t : ℝ) ⁻¹' Ω))
    (v : ℝ × V → ℝ) (values : ∀ z (hz : z ∈ Ω), v z = u.value ⟨z.1,time z hz⟩
      (j ⟨z.1,time z hz⟩ z.2)) {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix Coord Coord ℝ} {β : ℝ × V → Coord → ℝ}
    (sA : ∀ i k, ContDiffOn ℝ ∞ (fun z => A z i k) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    (sm : ContDiffOn ℝ ∞ v (Ω \ (Prod.snd ⁻¹' closure S)))
    (eqn : ∀ z ∈ Ω \ (Prod.snd ⁻¹' closure S), chartParabolicResidual A β 0 v z = 0) :
    ContDiffOn ℝ ∞ v Ω ∧ ∀ z ∈ Ω, chartParabolicResidual A β 0 v z = 0 := by
  obtain ⟨B,cap⟩ := bound
  apply smooth_heat_function_on_all_points_of_cubic_deletion op hR tube sA sB
    contDiffOn_const pos _ _ sm eqn
  · refine ⟨B,fun z hz => ?_⟩
    rw [values z hz,Real.norm_eq_abs]
    exact cap _ _
  · intro t
    by_cases ht : t ∈ J
    · let a : J := ⟨t,ht⟩
      obtain ⟨s,hs,prior⟩ := left t ht
      have cont := u.continuous_value_of_bounded_past F ⟨s,hs⟩ a prior B
        (fun y => (Real.norm_eq_abs _).trans_le (cap _ y))
      exact (cont.comp_continuousOn (slice a)).congr fun x hx => values (t,x) hx
    · have empty : Prod.mk t ⁻¹' Ω = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x hx => ht (time (t,x) hx))
      rw [empty]
      exact continuousOn_empty _

end RicciFlow.VolumeDichotomy
