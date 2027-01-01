/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.CompactNormalDisk
import RicciFlow.Geometry.Manifold.CompactSubsetChartCores

/-! # Finite coordinate bounds on the entire closed normal distance tube -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

/-- One finite cover of the complete closed three-radius tube controls every
finite order of actual mixed time, pole, and endpoint derivatives of squared
distance. The compact cores lie in the original open normal neighborhood. -/
theorem UniformNormalGeometry.distance_derivative_bounds (d : UniformNormalGeometry g a b)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hJab : Icc a b ⊆ J) :
    ∃ t : Finset (d.closedTube (3 * d.radius)),
    ∃ K : d.closedTube (3 * d.radius) → Set (ℝ × (E × E)),
      (∀ p, IsCompact (K p) ∧ K p ⊆ (extChartAt (𝓘(ℝ, ℝ).prod (I.prod I)) p.1).target ∧
        MapsTo (extChartAt (𝓘(ℝ, ℝ).prod (I.prod I)) p.1).symm (K p) d.graph.target) ∧
      (∀ q ∈ d.closedTube (3 * d.radius), ∃ p ∈ t,
        q ∈ (extChartAt (𝓘(ℝ, ℝ).prod (I.prod I)) p.1).source ∧
        extChartAt (𝓘(ℝ, ℝ).prod (I.prod I)) p.1 q ∈ interior (K p)) ∧
      ∀ m : ℕ, ∃ B > 0, ∀ p ∈ t, ∀ x ∈ K p, ∀ k ≤ m,
        ‖iteratedFDeriv ℝ k (normalDistanceSq g ∘
          (extChartAt (𝓘(ℝ, ℝ).prod (I.prod I)) p.1).symm) x‖ ≤ B := by
  have hR : 0 ≤ 3 * d.radius := mul_nonneg (by norm_num) d.radius_pos.le
  have hRr : 3 * d.radius < 4 * d.radius := by linarith [d.radius_pos]
  exact ChartedSpace.exists_compact_chart_cores_derivative_bounds
    (d.isCompact_closedTube hJ hg hJab hR hRr) d.graph.open_target
    (d.closedTube_subset hR hRr) d.distance_smooth

end RicciFlow.Geometry.Metric.Family
