import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.LocalTransverse
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.RoundCoordinates
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.RadialExtension
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The exact transverse cone distance after intrinsic round classification of its smooth link. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology ENNReal
namespace Metric.SplitCone.SmoothSurfaceLink
open DifferentialGeometry DifferentialGeometry.Geometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : E₃) 1
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- Intrinsic roundness determines the original ambient cone distance. The radial
extension gives the precise Euclidean image of every original ray at every radius. -/
theorem exists_roundCone_isometry (S : SmoothSurfaceLink n k Z) (hn : n = k + 3)
    (hgeo : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²), (∀ z v w, (roundMetric (E := E₃) (n := 2)).inner (e z)
      (mfderiv (𝓡 2) (𝓡 2) e z v) (mfderiv (𝓡 2) (𝓡 2) e z w) = S.linkMetric.inner z v w) →
      ∃ G : EuclideanCone Z ≃ᵢ E₃, G .vertex = 0 ∧
        ∀ (r : Ioi (0 : ℝ)) z, G (.ray r z) = r.val • ((e z : S²) : E₃) := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  let f := roundPolarDiffeomorph e
  let i := puncturedConeHomeomorph (Z := Z)
  let j : (positiveRadius × Z) ≃ₜ {v : E₃ // v ≠ 0} := f.toHomeomorph
  have hr (a : positiveRadius × Z) : dist (j a).val 0 = dist (i a).val .vertex := by
    change dist (a.1.val • ((e a.2 : S²) : E₃)) 0 = _
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos a.1.property]
    simp [i, transverseParameterRay, EuclideanCone.radius]
  have hp (a : positiveRadius × Z) : ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ t ∈ U,
      dist (j s).val (j t).val = dist (i s).val (i t).val := by
    obtain ⟨V, hV, hVd⟩ := S.exists_local_transverse_distance hn a
    obtain ⟨W, hW, hWd⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      (euclideanMetric (E := E₃)) puncturedThreeSpace (f a)
    let F (q : positiveRadius × Z) := (f q).val
    have hF : Continuous F := continuous_subtype_val.comp f.continuous
    refine ⟨V ∩ F ⁻¹' W, inter_mem hV (hF.continuousAt.preimage_mem_nhds hW), ?_⟩
    intro s hs t ht
    have hd := hVd s hs.1 t ht.1
    rw [← pullback_roundPolarDiffeomorph S e he, riemannianEDistOf_pullbackMetricCross,
      hWd (f s) (f t) hs.2 ht.2] at hd
    change riemannianEDistOf (standardEuclideanMetric E₃) (F s) (F t) = _ at hd
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, edist_dist] at hd
    change dist (F s) (F t) = dist (transverseParameterRay s) (transverseParameterRay t)
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal hd
  have hE (a b : E₃) : ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b :=
    ⟨Path.segment a b, fun s t => dist_lineMap_lineMap a b (s : ℝ) (t : ℝ)⟩
  obtain ⟨G, hG, hray⟩ := exists_isometryEquiv_of_common_punctured_coordinates
    EuclideanCone.vertex (0 : E₃) i j hr hp
    (exists_factor_geodesics_of_L2_product (0 : EuclideanSpace ℝ (Fin k)) hgeo) hE
  exact ⟨G, hG, fun r z => hray (⟨r.val, r.property⟩, z)⟩

end Metric.SplitCone.SmoothSurfaceLink
