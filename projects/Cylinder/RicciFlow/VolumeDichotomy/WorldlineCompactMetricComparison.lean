/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineMetricControl
import DifferentialGeometry.Geometry.Metric.Family.LocalEquivalence

/-! # Uniform near-time metric comparison on the transported compact ball -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smoothness of the actual Ricci-flow chart yields a uniform comparison with
its central metric on any fixed compact ball, after shrinking only the time window.
There is no global curvature bound assumption. -/
theorem worldline_eventually_metric_comparison_on_compact
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b t₀ c C : ℝ}
    (hT : Icc a b ⊆ T) (ha : a < t₀) (hb : t₀ < b)
    {K : Set M} (hK : IsCompact K) (hc : c < 1) (hC : 1 < C) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ v : TangentSpace I x,
      c * (g t₀).inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ C * (g t₀).inner x v v := by
  have hab : a ≤ b := ha.le.trans hb.le
  have hsm := (hg.locallySmooth a (hT (left_mem_Icc.mpr hab))
    b (hT (right_mem_Icc.mpr hab)) hab).metricFamilySmoothOn hab
  have he := eventually_metric_comparison_on_compact g hsm.metricTensor_cont
    (show t₀ ∈ (RealTimeInterval.closed a b hab).carrier from ⟨ha.le,hb.le⟩) hK hc hC
  change ∀ᶠ t in 𝓝[Icc a b] t₀, _ at he
  rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ha hb)] at he

end RicciFlow.VolumeDichotomy
