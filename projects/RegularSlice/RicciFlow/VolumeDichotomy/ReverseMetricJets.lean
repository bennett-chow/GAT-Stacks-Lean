/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformMetricReference
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence

/-! # Uniform reference change for actual metric jets on compact time windows

The reference-change constant is derived from joint smoothness of the model
and compactness. In particular no convergence measured in the moving model
metric is assumed.
-/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Relative metric jets also tend uniformly to zero when measured with the
source connection and source tensor norm. A larger compact supplies the open buffer. -/
theorem eventually_reverse_relative_metric_jets_lt
    (R : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ))
    (hconv : ∀ K : Set M, IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ j in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn K p (G j t) (g t) R < η)
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ x ∈ C, ∀ r ≤ p,
      metricDerivNorm r (g t) (G j t) (G j t) x < ε := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K,hK,hCK⟩ := exists_compact_superset hC
  obtain ⟨δ,hδ,hδ1,hdim,hbudget⟩ := exists_metric_reference_change_delta
    (E := E) p (half_pos hε)
  filter_upwards [eventually_relative_metric_jets_lt R g G hab hg hK p
    (hconv K hK p) hδ] with j hj
  intro t ht x hx r hr
  have hb := metric_deriv_norm_reference_change_le isOpen_interior
    (g t) (G j t) (g t) p hδ.le hδ1.le hdim hbudget
    (fun y _ k _ => by rw [metricDerivNorm_self]; exact hδ.le)
    (fun y hy k hk => (hj t ht y (interior_subset hy) k hk).le)
    x (hCK hx) r hr
  exact hb.trans_lt (half_lt_self hε)
end RicciFlow.VolumeDichotomy
