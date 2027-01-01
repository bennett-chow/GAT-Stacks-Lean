/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBuffer
import Mathlib.Topology.MetricSpace.Thickening

/-! # Relatively compact distance buffers for retained kernel mass

Properness produces the spatial distance buffer around the time-uniform
high-mass compact set. This theorem uses one fixed distance; comparison of a
smooth time-dependent metric on a compact slab is a separate geometric step.
-/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- A compact-time family of pole probabilities has a common high-mass
compact set inside a relatively compact open domain with any prescribed
positive distance buffer, in a proper ambient metric. -/
theorem exists_compact_kernel_distance_buffer
    {X T : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace T]
    (μ : T → ProbabilityMeasure X) {J : Set T} (hJ : IsCompact J)
    (hμ : ContinuousOn μ J) {ε : ℝ≥0∞} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K U : Set X, IsCompact K ∧ IsOpen U ∧ IsCompact (closure U) ∧ K ⊆ U ∧
      (∀ t ∈ J, (μ t : Measure X) Kᶜ ≤ ε) ∧
      ∀ p ∈ K, ∀ q ∉ U, R < dist p q := by
  obtain ⟨K, hK, hmass⟩ := exists_compact_kernel_buffer μ hJ hμ hε
  let U := thickening (R+1) K
  refine ⟨K, U, hK, isOpen_thickening, ?_, ?_, hmass, ?_⟩
  · exact hK.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening (R+1) K)
  · exact self_subset_thickening (by positivity) K
  · intro p hp q hq
    by_contra hd
    apply hq
    exact mem_thickening_iff.mpr ⟨p, hp,
      by simpa only [dist_comm] using (le_of_not_gt hd).trans_lt (lt_add_one R)⟩

/-- A positive-mass chart meets the retained compact set, and every point
within the prescribed distance of that intersection belongs to the buffer. -/
theorem kernel_chart_intersection_stays_in_buffer
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {B K U : Set X} {a : ℝ≥0∞} {R : ℝ}
    (hB : a < μ B) (hK : μ Kᶜ ≤ a)
    (hbuffer : ∀ p ∈ K, ∀ q ∉ U, R < dist p q) :
    ∃ p ∈ B ∩ K, ∀ q, dist p q ≤ R → q ∈ U := by
  obtain ⟨p, hp⟩ := nonempty_inter_of_kernel_mass μ hB hK
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hout
  exact (not_lt_of_ge hq) (hbuffer p hp.2 q hout)

end RicciFlow.VolumeDichotomy
