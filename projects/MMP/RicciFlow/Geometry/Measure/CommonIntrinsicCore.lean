/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CompletedIntrinsicBallVolume
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Completion

/-!
# One compact regular core for an entire native metric family

The original finite dominating measure chooses one compact core before the
metric index. Original-volume noncollapse forces each small ball to meet it.
Canonical completion density extends the strict net property to every
completed point, without identifying the different completions.
-/

noncomputable section
open Set Manifold MeasureTheory UniformSpace
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform domination and original-volume noncollapse select one compact
regular core simultaneously for every actual intrinsic completion. -/
theorem exists_common_compact_intrinsic_core
    {ι : Type*} [Nonempty ι] (g : ι → SmoothRiemannianMetric I M)
    (Ω : MeasureTheory.Measure M) [IsFiniteMeasure Ω] {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hdom : ∀ i, riemannianVolumeMeasure I M (g i) ≤ Ω)
    (hlower : ∀ i (x : M), ENNReal.ofReal b ≤
      riemannianVolumeMeasure I M (g i)
        {y | riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 2)}) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    ∃ K : Set M, IsCompact K ∧ Ω Kᶜ < ENNReal.ofReal b ∧
      ∀ i,
        let : PseudoMetricSpace M := (g i).toPseudoMetricSpace
        ∀ z : Completion M, ∃ x ∈ K, dist z (x : Completion M) < r := by
  classical
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : PseudoMetricSpace M := (g (Classical.arbitrary ι)).toPseudoMetricSpace
  obtain ⟨K, _, hK, hΩ⟩ :=
    (MeasurableSet.univ : MeasurableSet (univ : Set M)).exists_isCompact_sdiff_lt
    (μ := Ω) (measure_ne_top Ω univ) (ENNReal.ofReal_pos.mpr hb).ne'
  have htail : Ω Kᶜ < ENNReal.ofReal b := by simpa only [← compl_eq_univ_sdiff] using hΩ
  have hmeet (i : ι) (x : M) : ∃ y ∈ K,
      riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 2) := by
    by_contra! hn
    have hsub : {y | riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 2)} ⊆ Kᶜ := by
      intro y hy hyK
      exact (not_lt_of_ge (hn y hyK)) hy
    have hle := (hlower i x).trans ((hdom i _).trans (measure_mono hsub))
    exact (not_le_of_gt htail) hle
  dsimp only
  refine ⟨K, hK, htail, ?_⟩
  intro i
  let : PseudoMetricSpace M := (g i).toPseudoMetricSpace
  intro z
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt z (half_pos hr)
  obtain ⟨y, hyK, hxy⟩ := hmeet i x
  have hxy' : dist (x : Completion M) (y : Completion M) < r / 2 := by
    rw [← (g i).toPseudoMetricSpace_edist] at hxy
    rw [← Completion.edist_eq x y, edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hr)).mp hxy
  refine ⟨y, hyK, ?_⟩
  calc
    dist z (y : Completion M) ≤ dist z (x : Completion M) +
        dist (x : Completion M) (y : Completion M) := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add hx hxy'
    _ = r := add_halves r

end DifferentialGeometry.Geometry.Measure
