/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.LocalTransverse
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.RicciFlat

/-! The local distance of the transverse smooth metric agrees with the actual cone distance. -/
noncomputable section
open Manifold Metric Set Filter WithLp
open scoped ContDiff Manifold Topology ENNReal
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.FourManifold
variable {k n d : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The locally measured chord distances of the actual cone are exactly the local
distances of its smooth transverse Riemannian metric. -/
theorem SmoothAngularLink.exists_local_transverse_distance [CompactSpace Z]
    (S : SmoothAngularLink n k d Z) (hn : n = k + d + 1) (p : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      riemannianEDistOf (smoothConeMetric S.linkMetric) x y =
        edist (transverseParameterRay x) (transverseParameterRay y) := by
  let := S.regionAtlas
  let := S.regionManifold
  let := S.linkAtlas
  let := S.linkManifold
  let F (q : positiveRadius × Z) := polarPoint (((0 : Euc k), q.1), q.2)
  have hF : Continuous F :=
    continuous_polarPoint.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  obtain ⟨V, hV, he⟩ := S.localDistance (F p)
  refine ⟨F ⁻¹' V, hF.continuousAt.preimage_mem_nhds hV, ?_⟩
  intro x hx y hy
  rw [← riemannianEDistOf_prod_right (euclideanMetric (E := Euc k))
      (smoothConeMetric S.linkMetric) 0 x y,
    ← pullback_angularPolarMetric_regroup, riemannianEDistOf_pullbackMetricCross,
    ← S.polarDiffeomorph_metric hn, riemannianEDistOf_pullbackMetricCross]
  change riemannianEDistOf S.regionMetric (F x) (F y) = _
  rw [he _ hx _ hy, edist_dist, edist_dist]
  congr 1
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist (F x).val (F y).val ^ 2 = _
  rw [prod_dist_sq_eq_of_L2]
  simp [F, polarPoint, transverseParameterRay]

end Metric.SplitCone
