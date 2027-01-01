import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.TransverseMetric
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! The positive transverse cone has its actual cone distances locally, on pairs of points. -/
noncomputable section
open Manifold Metric Set Filter WithLp
open scoped ContDiff Manifold Topology ENNReal
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The actual positive transverse ray, with radius and angular direction as parameters. -/
def transverseParameterRay (p : positiveRadius × Z) : EuclideanCone Z :=
  EuclideanCone.ray ⟨p.1.val, p.1.property⟩ p.2

theorem continuous_transverseParameterRay : Continuous (transverseParameterRay (Z := Z)) := by
  let r (p : positiveRadius × Z) : NNReal := ⟨p.1.val, p.1.property.le⟩
  have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).subtype_mk _
  exact (EuclideanCone.continuous_polar.comp (hr.prodMk continuous_snd)).congr
    (fun p => EuclideanCone.ofPolar_pos p.1.property p.2)

/-- Polar parameters give global coordinates on the cone with its tip removed. -/
def puncturedConeHomeomorph [CompactSpace Z] :
    (positiveRadius × Z) ≃ₜ {x : EuclideanCone Z // x ≠ EuclideanCone.vertex} := by
  let P := {x : EuclideanCone Z // x ≠ EuclideanCone.vertex}
  let f (p : positiveRadius × Z) : P := ⟨transverseParameterRay p, by simp [transverseParameterRay]⟩
  have hf : Continuous f := continuous_transverseParameterRay.subtype_mk _
  have rpos (x : P) : 0 < x.val.radius := by
    rcases x with ⟨x, hx⟩
    cases x with
    | vertex => contradiction
    | ray r _ => exact r.property
  let r (x : P) : positiveRadius := ⟨x.val.radius, rpos x⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    simpa only [EuclideanCone.dist_vertex_right] using
      ((continuous_subtype_val (p := fun x : EuclideanCone Z => x ≠ .vertex)).dist
        (continuous_const (y := .vertex)))
  have prop : IsProperMap f := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun K hK => ?_⟩
    apply ((hK.image hr).prod (isCompact_univ (X := Z))).of_isClosed_subset
      (hK.isClosed.preimage hf)
    exact fun p hp => ⟨⟨f p, hp, rfl⟩, trivial⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have hh := EuclideanCone.ray.inj (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Subtype.val hh.1)) hh.2
    · rintro ⟨x, hx⟩
      cases x with
      | vertex => contradiction
      | ray r z => exact ⟨(⟨r.val, r.property⟩, z), rfl⟩
  exact (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hf, prop.isClosedMap, bij⟩).homeomorph _

@[simp] theorem puncturedConeHomeomorph_val [CompactSpace Z] (p : positiveRadius × Z) :
    (puncturedConeHomeomorph p).val = transverseParameterRay p := rfl

/-- The locally measured chord distances of the actual cone are exactly the local
distances of its smooth transverse Riemannian metric. -/
theorem SmoothSurfaceLink.exists_local_transverse_distance [CompactSpace Z]
    (S : SmoothSurfaceLink n k Z) (hn : n = k + 3) (p : positiveRadius × Z) :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      riemannianEDistOf (transverseMetric S) x y =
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
  rw [← riemannianEDistOf_prod_right (euclideanMetric (E := Euc k)) (transverseMetric S) 0 x y,
    ← pullback_polarMetric_regroup, riemannianEDistOf_pullbackMetricCross,
    ← S.polarDiffeomorph_metric hn, riemannianEDistOf_pullbackMetricCross]
  change riemannianEDistOf S.regionMetric (F x) (F y) = _
  rw [he _ hx _ hy, edist_dist, edist_dist]
  congr 1
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change dist (F x).val (F y).val ^ 2 = _
  rw [prod_dist_sq_eq_of_L2]
  simp [F, polarPoint, transverseParameterRay]

end Metric.SplitCone
