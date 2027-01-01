/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.Distance.CompactMinimizer
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Actual complete Riemannian distance gives canonical properness and constant-speed paths.
The pinned compact minimizer theorem is reparametrized on the unit interval. -/

noncomputable section
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold _root_.Topology
namespace DifferentialGeometry.Geometry.Riemannian
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The canonical distance of a complete connected Riemannian manifold admits
constant-speed paths on the unit interval. -/
theorem exists_constant_speed_path (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p q : M) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ∃ γ : Path p q, ∀ s t, dist (γ s) (γ t) = dist s t * dist p q := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let D := (riemannianEDistOf g p q).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hR : riemannianEDistOf g p q < ENNReal.ofReal (D + 1) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p q)).mpr (lt_add_one _)
  obtain ⟨γ, h0, h1, _, hd⟩ :=
    exists_distance_parametrized_minimizer_of_isCompact_riemannianClosedBall
      g p q hR (hg.closedEBall_isCompact p (D + 1))
  let F : unitInterval → M := fun t => γ (D * (t : ℝ))
  have hmem (t : unitInterval) : D * (t : ℝ) ∈ Icc 0 D :=
    ⟨mul_nonneg hD t.property.1, mul_le_of_le_one_right hD t.property.2⟩
  have hFd (s t : unitInterval) : dist (F s) (F t) = dist s t * dist p q := by
    change (riemannianEDistOf g (γ (D * (s : ℝ))) (γ (D * (t : ℝ)))).toReal = _
    rw [hd _ (hmem s) _ (hmem t), ENNReal.toReal_ofReal (abs_nonneg _)]
    change |D * (s : ℝ) - D * (t : ℝ)| = |(s : ℝ) - (t : ℝ)| * D
    rw [← mul_sub, abs_mul, abs_of_nonneg hD, mul_comm]
  have hLip : LipschitzWith (Real.toNNReal (dist p q)) F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [hFd, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  have hF0 : F 0 = p := by simpa [F] using h0
  have hF1 : F 1 = q := by simpa [F, D] using h1
  exact ⟨⟨⟨F, hLip.continuous⟩, hF0, hF1⟩, hFd⟩
end DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry
open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold _root_.Topology
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Completeness of the actual Riemannian metric gives properness of its canonical distance. -/
theorem RiemannianMetricComplete.properSpace_toPseudoMetricSpace
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g) :
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    ProperSpace M := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro x r hr
  rw [← Metric.closedEBall_ofReal hr]
  convert hg.closedEBall_isCompact x r using 1
  ext y
  change riemannianEDistOf g y x ≤ ENNReal.ofReal r ↔
    riemannianEDistOf g x y ≤ ENNReal.ofReal r
  rw [riemannianEDistOf_comm g y x]
end DifferentialGeometry
