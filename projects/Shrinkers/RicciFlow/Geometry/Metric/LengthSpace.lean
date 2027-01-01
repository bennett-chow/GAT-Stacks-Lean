/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.Topology.MetricSpace.LengthSpace

/-!
# The original compact Riemannian metric is a length space

The metric is the original C¹-path-infimum distance of the given smooth metric.
Near-minimizing smooth paths supply approximate midpoints by the intermediate
value theorem. Compactness supplies completeness for the metric midpoint
criterion, whose conclusion uses variation of continuous paths.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal

/-- The original Riemannian pseudometric of a compact Hausdorff preconnected
smooth manifold is a length space, with length defined by path variation. -/
theorem DifferentialGeometry.SmoothRiemannianMetric.isLengthSpace_toPseudoMetricSpace
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    IsLengthSpace M := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  change IsLengthSpace M
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hedist (x y : M) : edist x y = Manifold.riemannianEDist I x y := rfl
  apply isLengthSpace_of_forall_exists_max_dist_le
  intro x y ε hε
  have hnear : Manifold.riemannianEDist I x y < ENNReal.ofReal (dist x y + ε) := by
    rw [← hedist, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).2
      (lt_add_of_pos_right _ hε)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hnear
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn
  have hhalf : dist x y / 2 ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
    rw [hγ0, hγ1, dist_self]
    constructor <;> linarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc zero_le_one hc hhalf
  have hleft : edist x (γ t) ≤ Manifold.pathELength I γ 0 t := by
    rw [hedist]
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγ0 rfl ht.1
  have hright : edist (γ t) y ≤ Manifold.pathELength I γ t 1 := by
    rw [hedist]
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hγ1 ht.2
  have hsum : edist x (γ t) + edist (γ t) y < ENNReal.ofReal (dist x y + ε) := by
    calc
      edist x (γ t) + edist (γ t) y
          ≤ Manifold.pathELength I γ 0 t + Manifold.pathELength I γ t 1 :=
        add_le_add hleft hright
      _ = Manifold.pathELength I γ 0 1 := Manifold.pathELength_add ht.1 ht.2
      _ < ENNReal.ofReal (dist x y + ε) := hlen
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hsum
  have hsum' : dist x (γ t) + dist (γ t) y < dist x y + ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)).1 hsum
  refine ⟨γ t, max_le ?_ ?_⟩ <;> dsimp only at heq <;> linarith
