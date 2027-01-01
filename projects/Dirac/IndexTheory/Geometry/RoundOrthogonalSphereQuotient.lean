import IndexTheory.Topology.FreeOrthogonalSphereQuotient
import DifferentialGeometry.Geometry.Metric.Quotient
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction

/-!
# The round metric on the actual finite free orthogonal quotient

The metric descends from the actual round metric and actual representation;
no caller-supplied quotient metric or metric invariance hypothesis is required.
-/

namespace IndexTheory

open Metric Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

noncomputable section

variable {Γ E : Type*} [Group Γ] [Finite Γ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- The canonical orbit quotient has a unique smooth metric whose pullback through
its actual projection is the round sphere metric, together with the actual covering
and the exact fiber degree. -/
theorem exists_roundMetric_orthogonalSphereQuotient
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hfree : ∀ a : Γ, ∀ x : sphere (0 : E) 1, ρ a (x : E) = x → a = 1) :
    letI := orthogonalSphereAction ρ
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
      letI := c
      ∃ hm : IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
        letI := hm
        ∃ hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
            (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))),
          (∃! g : SmoothRiemannianMetric (𝓡 n)
              (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
            localPullMetric g (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) hp =
              roundMetric (E := E) (n := n)) ∧
          IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) ∧
          ∀ q : MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1),
            {x : sphere (0 : E) 1 |
              Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) x = q}.encard =
                (Nat.card Γ : ℕ∞) := by
  let := orthogonalSphereAction ρ
  let : ContinuousConstSMul Γ (sphere (0 : E) 1) := {
    continuous_const_smul := fun a => (sphereMap_contMDiff (n := n) (ρ a)).continuous }
  obtain ⟨c, hm, hp, hcover, hcard⟩ :=
    exists_smooth_orthogonalSphereQuotient (n := n) ρ hfree
  let := c
  let := hm
  refine ⟨c, hm, hp, ?_, hcover, hcard⟩
  apply exists_unique_metric_of_surjective_localDiffeomorph
    (roundMetric (E := E) (n := n))
    (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) hp Quotient.mk_surjective
  intro x y hxy
  have horbit : x ∈ MulAction.orbit Γ y := Quotient.exact hxy
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp horbit
  have ha' : sphereDiffeo (n := n) (ρ a) y = x := ha
  subst x
  have hcomp : Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) ∘
      (sphereDiffeo (n := n) (ρ a) : sphere (0 : E) 1 → sphere (0 : E) 1) =
      Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) := by
    funext z
    change Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) (a • z) =
      Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) z
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  exact localPushInner_eq_of_fiber_preserving_isometry
    (roundMetric (E := E) (n := n))
    (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) hp
    (sphereDiffeo (n := n) (ρ a)) hcomp (pullbackMetric_round_eq (ρ a)) y

end
end IndexTheory
