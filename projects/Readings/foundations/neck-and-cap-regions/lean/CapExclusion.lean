/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Neck.CapSeparation
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

/-!
# Two ways to exclude a cap in the cutoff-neck argument

A later neck misses a tracked set with a positively curved pole. In the other direction,
a compact cap with interior cannot lie in a sufficiently accurate surface-product chart.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.CapExclusion

/-- A uniform later-neck tolerance from cap-scale bounds and a positive sectional pole. -/
theorem tracked_set_disjoint_of_sectional_pole {C D c : ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] (g : SmoothRiemannianMetric I3 M)
        (δ : ℝ) (p : M), δ ≤ η → ∀ (cut : SpatialNeck g δ p)
        (K : Set M) (q : ℝ) (hq : 0 < q),
        (∀ x ∈ K, metricScalarAt g x ≤ C * q) →
        (∀ x ∈ K, ∀ y ∈ K, riemannianEDistOf (scaleMetric q hq g) x y ≤ ENNReal.ofReal D) →
        ∀ z ∈ K, c * q ≤ metricScalarAt g z →
          SectionalBoundedBelowAt g z (metricScalarAt g z / 8) →
          Disjoint K (cut.map '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨η, hη, hsep⟩ :=
    exists_neck_separation_tolerance_of_ricci_lower_bound hC hD (show 0 < c / 4 by positivity)
  refine ⟨η, hη, ?_⟩
  intro M _ _ _ _ g δ p hδ cut K q hq hR hdiam z hz hscalar hsec
  apply hsep M g δ p hδ cut K q hq hR hdiam z hz
  intro v
  have hRic := ricci_lower_of_sectionalBoundedBelowAt g z hsec v
  have hdim : Module.finrank ℝ ThreeSpace - 1 = 2 := by simp [ThreeSpace]
  rw [hdim] at hRic
  have hv := metric_inner_self_nonneg g z v
  nlinarith [mul_le_mul_of_nonneg_right hscalar hv]

section ApproximateProduct

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] {g : SmoothRiemannianMetric I3 M} {ε : ℝ} {p : M}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N]

set_option backward.isDefEq.respectTransparency false in
/-- For a surface times a line, the sectional numerator is surface curvature times
the squared area of the projected pair; the formula applies to any pair of tangent vectors. -/
theorem product_sectional_numerator
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (x : N × ℝ) (u w : TangentSpace (J.prod 𝓘(ℝ, ℝ)) x) :
    metricRm04StandardAt (h.prod (euclideanMetric (E := ℝ))) x u w w u =
      metricScalarAt h x.1 / 2 *
        (h.inner x.1 u.1 u.1 * h.inner x.1 w.1 w.1 -
          h.inner x.1 u.1 w.1 * h.inner x.1 w.1 u.1) := by
  have hflat := riemannOp_eq_zero_of_finrank_le_one
    (DifferentialGeometry.Geometry.Connection.LeviCivita (euclideanMetric (E := ℝ)))
    (by simp : Module.finrank ℝ ℝ ≤ 1) x.2 u.2 w.2 w.2
  calc
    _ = metricRm04StandardAt h x.1 u.1 w.1 w.1 u.1 := by
      rw [rm04_eq_inner_riem (h.prod (euclideanMetric (E := ℝ))) x u w w u,
        rm04_eq_inner_riem h x.1 u.1 w.1 w.1 u.1, riemannOp_productMetric,
        SmoothRiemannianMetric.prod_inner]
      simp [hflat]
    _ = _ := metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two h hdim x.1 u.1 w.1 w.1 u.1

variable [ConnectedSpace N] [SigmaCompactSpace N]

/-- The middle sphere is a single smooth graph over the whole surface in a close product chart. -/
theorem middle_sphere_is_graph
    (neck : SpatialNeck g ε p) (hε : ε ≤ 1 / 1000)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V) (himage : ∀ s : Sphere 2, neck.map (s, 0) ∈ V)
    {η : ℝ} (hη : η ≤ 1 / 4) (hsharp : 720 * η < metricScalarAt g p / 16)
    (hclose : ∀ y : V, y.val ∈ range (fun s : Sphere 2 => neck.map (s, 0)) →
      ∀ m : ℕ, m ≤ 2 → metricDerivNorm m
        (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η) :
    ∃ (ψ : N ≃ₘ⟮J, I2⟯ Sphere 2) (a : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ a ∧
      ∀ z : N, (Φ.symm ⟨neck.map (ψ z, 0), himage (ψ z)⟩).val = (z, a z) := by
  have hs : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ := ⟨neg_lt_zero.mpr (inv_pos.mpr neck.eps_pos),
    inv_pos.mpr neck.eps_pos⟩
  exact neck.exists_diffeomorph_graph_in_product_chart hε hs h hdim O V Φ himage hη hsharp hclose

/-- A neck's middle sphere in a close product chart cannot bound a compact core with interior. -/
theorem middle_sphere_excludes_compact_cap
    (neck : SpatialNeck g ε p) (hε : ε ≤ 1 / 1000)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V)
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) (hKi : (interior K).Nonempty)
    {η : ℝ} (hη : η ≤ 1 / 4) (hsharp : 720 * η < metricScalarAt g p / 16)
    (hclose : ∀ y : V, y.val ∈ frontier K → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η) :
    frontier K ≠ range (fun s : Sphere 2 => neck.map (s, 0)) := by
  intro hfront
  have hs : (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ := ⟨neg_lt_zero.mpr (inv_pos.mpr neck.eps_pos),
    inv_pos.mpr neck.eps_pos⟩
  have hempty := neck.interior_eq_empty_of_frontier_in_product_chart hε hs h hdim O V Φ hK hKV
    hfront hη hsharp hclose
  exact not_nonempty_empty (hempty ▸ hKi)

end ApproximateProduct
end RicciFlow.CapExclusion
