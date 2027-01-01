/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Uniform domination of the actual evolving volume on a compact slab

The local metric hypothesis controls its actual density ratio with respect to
any fixed smooth metric. One constant bounds all measurable and nonmeasurable
sets simultaneously, including both endpoints of the compact time set.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual slice volume is bounded by one constant times a fixed actual
Riemannian volume, uniformly over the compact locally smooth time set. -/
theorem LocallySmoothOn.exists_volume_dominating_constant
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M) :
    ∃ C ≥ 0, ∀ t ∈ J, riemannianVolumeMeasure I M (g t) ≤
      ENNReal.ofReal C • riemannianVolumeMeasure I M q := by
  have hc := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  obtain ⟨B, hB⟩ := (hJ.prod isCompact_univ).exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht
  rw [riemannianVolumeMeasure_eq_withDensity q (g t)]
  have hh : (fun x => ENNReal.ofReal (riemannianVolumeDensity q (g t) x)) ≤
      fun _ => ENNReal.ofReal (max B 0) := by
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans ((hB (t, x) ⟨ht, mem_univ _⟩).trans (le_max_left _ _))
  simpa only [withDensity_const] using withDensity_mono (Eventually.of_forall hh)

end RicciFlow.Geometry.Metric.Family
