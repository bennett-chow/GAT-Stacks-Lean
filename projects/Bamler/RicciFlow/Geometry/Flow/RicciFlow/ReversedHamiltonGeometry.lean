/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry
import RicciFlow.Geometry.Metric.Family.AffineTimeChange

/-! # Actual reversed Ricci-flow geometry for conjugate Hamilton comparison -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Reversal preserves the local metric extensions on the exact closed slab. -/
theorem reversed_ricci_flow_locally_smooth
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) :
    LocallySmoothOn (fun s => g (b - s)) (Icc 0 (b - a)) := by
  have hg := (hflow.metric_local_extension.comp_affine (-1) b).mono
    (show Icc 0 (b - a) ⊆ {s : ℝ | -1 * s + b ∈ Icc a b} by
      intro s hs
      constructor <;> linarith [hs.1, hs.2])
  have he : (fun s => g (-1 * s + b)) = (fun s => g (b - s)) := by
    funext s
    congr 1
    ring
  rw [he] at hg
  exact hg

/-- The reversed actual metric has derivative plus twice Ricci; the tensor in
Hamilton's convention is minus Ricci, not the forward Ricci tensor. -/
theorem reversed_ricci_flow_metric_derivative
    (g : ℝ → SmoothRiemannianMetric I M) {a b s : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (hs : s ∈ Ioo 0 (b - a))
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun r => (g (b - r)).inner x v w)
      (-2 * (-metricRicciAt (g (b - s)) x) (vec2 v w)) s := by
  have ht : b - s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd := ((hflow.equation (b - s) ⟨ht.1.le, ht.2.le⟩ x v w).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).comp s ((hasDerivAt_id s).const_sub b)
  have he : -2 * (-metricRicciAt (g (b - s)) x) (vec2 v w) =
      -2 * ricciTensor (g (b - s)) x v w * -1 := by
    simp only [neg_apply, metricRicciAt_apply_eq_ricciTensor]
    ring
  rw [he]
  exact hd

/-- The actual reversed volume-rate bound has the same absolute coefficient. -/
theorem reversed_volume_rate_le_of_curvature_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b B s : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    (hs : s ∈ Ioo 0 (b - a)) (x : M) :
    |(1 / 2) * traceTimeDerivMetric I (fun r => g (b - r)) s x| ≤
      (Module.finrank ℝ E : ℝ)^2 * B := by
  rw [traceTimeDerivMetric_reflect, mul_neg, abs_neg]
  exact abs_volume_rate_le_of_curvature_bound g hflow hRm
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ x

end RicciFlow.Geometry.Flow
