import IndexTheory.Topology.OrientedOrthogonalSphereQuotient
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction

/-! # The round metric on the oriented actual quotient -/

noncomputable section
open Metric Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The oriented quotient's very same smooth structure admits a unique metric
whose pullback by its actual projection is the round sphere metric. -/
theorem exists_unique_roundMetric_orientedOrthogonalSphereQuotient :
    ∃! g : SmoothRiemannianMetric (𝓡 3)
        (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier,
      localPullMetric g (orthogonalSphereProjection ρ hdet hfree)
          (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree) =
        roundMetric (E := E4) (n := 3) := by
  let := orthogonalSphereAction ρ
  let p := orthogonalSphereProjection ρ hdet hfree
  let hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  apply exists_unique_metric_of_surjective_localDiffeomorph
    (roundMetric (E := E4) (n := 3)) p hp Quotient.mk_surjective
  intro x y hxy
  have horbit : x ∈ MulAction.orbit Γ y := Quotient.exact hxy
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp horbit
  have ha' : sphereDiffeo (n := 3) (ρ a) y = x := ha
  subst x
  have hcomp : p ∘ (sphereDiffeo (n := 3) (ρ a) : S3 → S3) = p := by
    funext z
    change Quotient.mk (MulAction.orbitRel Γ S3) (a • z) =
      Quotient.mk (MulAction.orbitRel Γ S3) z
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  exact localPushInner_eq_of_fiber_preserving_isometry
    (roundMetric (E := E4) (n := 3)) p hp
    (sphereDiffeo (n := 3) (ρ a)) hcomp (pullbackMetric_round_eq (ρ a)) y

/-- The uniquely descended round metric on the oriented quotient. -/
def orientedOrthogonalSphereRoundMetric :
    SmoothRiemannianMetric (𝓡 3)
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier :=
  (exists_unique_roundMetric_orientedOrthogonalSphereQuotient ρ hdet hfree).choose

/-- Metric descent uses the same map, atlas and orientation as the oriented
finite covering, so these structures can be used together downstream. -/
theorem localPullMetric_orientedOrthogonalSphereRoundMetric :
    localPullMetric (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereProjection ρ hdet hfree)
        (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree) =
      roundMetric (E := E4) (n := 3) :=
  (exists_unique_roundMetric_orientedOrthogonalSphereQuotient ρ hdet hfree).choose_spec.1

end IndexTheory
