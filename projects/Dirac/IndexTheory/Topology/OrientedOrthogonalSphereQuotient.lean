import IndexTheory.Topology.FreeOrthogonalSphereQuotient
import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
import DifferentialGeometry.Topology.Manifold.SphereIsometryOrientation
import DifferentialGeometry.Topology.Manifold.ClosedOrientedPullback
import DifferentialGeometry.Geometry.Metric.Sphere.FreeOrthogonalAction
import Mathlib.Topology.Homeomorph.Quotient
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-!
# The oriented quotient of an actual free special orthogonal representation

The existing spherical-space-form construction is applied to the image of the
supplied representation. Its smooth structure and orientation are transported
through the quotient homeomorphism induced by the identity on the unit sphere.
The resulting carrier is the existing orbit quotient by the original group.
-/

namespace IndexTheory

open Metric Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

noncomputable section

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1

private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- The image of the supplied free special orthogonal representation, equipped
with the existing spherical-space-form structure. -/
def orthogonalRepresentationSpaceFormGroup
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    SphericalSpaceFormGroup where
  group := ρ.range
  finite := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  positive := by
    intro a
    obtain ⟨b, hb⟩ := a.2
    apply sphereDiffeo_preservesOrientation_of_det_eq_one
    rw [← hb]
    exact hdet b
  free := by
    intro a x ha
    obtain ⟨b, hb⟩ := a.2
    have hbx : ρ b (x : E4) = x := by
      rw [hb]
      exact congrArg Subtype.val ha
    have hb1 := hfree b x hbx
    apply Subtype.ext
    change (a : E4 ≃ₗᵢ[ℝ] E4) = 1
    rw [← hb, hb1, map_one]

/-- The group at infinity has exactly the order of the original acting group. -/
theorem card_orthogonalRepresentationSpaceFormGroup
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    Nat.card (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).group = Nat.card Γ := by
  have hρ : Function.Injective ρ :=
    orth_rep_injective_of_free_sphere_action (n := 3) ρ
      (fun a x hx => hfree a x (congrArg Subtype.val hx))
  exact (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm

/-- Identity on the sphere induces the canonical homeomorphism from the quotient
by the original group to the existing spherical-space-form quotient of its image. -/
def orthogonalSphereQuotientHomeomorph
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    letI := orthogonalSphereAction ρ
    MulAction.orbitRel.Quotient Γ S3 ≃ₜ
      (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).Orbit := by
  let := orthogonalSphereAction ρ
  apply Homeomorph.Quotient.congrRight
  intro x y
  change x ∈ MulAction.orbit Γ y ↔
    x ∈ MulAction.orbit (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).group y
  rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨ρ a, ⟨a, rfl⟩⟩, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := a.2
    refine ⟨b, Subtype.ext ?_⟩
    change ρ b (y : E4) = (x : E4)
    rw [hb]
    exact congrArg Subtype.val ha

/-- The quotient identification commutes with the actual projection. -/
@[simp] theorem orthogonalSphereQuotientHomeomorph_projection
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) (x : S3) :
    letI := orthogonalSphereAction ρ
    orthogonalSphereQuotientHomeomorph ρ hdet hfree
        (Quotient.mk (MulAction.orbitRel Γ S3) x) =
      (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).projection x := rfl

/-- The inverse identification has the same projection compatibility. -/
@[simp] theorem orthogonalSphereQuotientHomeomorph_symm_projection
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) (x : S3) :
    letI := orthogonalSphereAction ρ
    (orthogonalSphereQuotientHomeomorph ρ hdet hfree).symm
        ((orthogonalRepresentationSpaceFormGroup ρ hdet hfree).projection x) =
      Quotient.mk (MulAction.orbitRel Γ S3) x := rfl

/-- The actual orbit quotient, with the smooth oriented structure received from
its existing spherical-space-form model. -/
def orthogonalSphereQuotientManifold
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    ConnectedClosedOrientedManifold 3 :=
  (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).manifold.pullback
    (orthogonalSphereQuotientHomeomorph ρ hdet hfree)

/-- The oriented construction retains the original orbit quotient as its carrier. -/
@[simp] theorem orthogonalSphereQuotientManifold_carrier
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    letI := orthogonalSphereAction ρ
    (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier =
      MulAction.orbitRel.Quotient Γ S3 := rfl

/-- The canonical oriented diffeomorphism to the existing space-form model. -/
def orthogonalSphereQuotientOrientedDiffeomorph
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    ClosedOrientedManifold.OrientedDiffeomorph
      (orthogonalSphereQuotientManifold ρ hdet hfree).toClosedOrientedManifold
      (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).manifold.toClosedOrientedManifold :=
  (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).manifold.pullbackOrientedDiffeomorph
    (orthogonalSphereQuotientHomeomorph ρ hdet hfree)

/-- The quotient projection into its oriented smooth structure. -/
def orthogonalSphereProjection
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    S3 → (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier :=
  letI := orthogonalSphereAction ρ
  Quotient.mk (MulAction.orbitRel Γ S3)

/-- The actual projection is surjective. -/
theorem orthogonalSphereProjection_surjective
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    Function.Surjective (orthogonalSphereProjection ρ hdet hfree) :=
  Quotient.mk_surjective

/-- Equality in the quotient is exactly the supplied representation's orbit
relation on the original sphere. -/
theorem orthogonalSphereProjection_eq_iff
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) (x y : S3) :
    orthogonalSphereProjection ρ hdet hfree x =
        orthogonalSphereProjection ρ hdet hfree y ↔
      ∃ a : Γ, ρ a (y : E4) = (x : E4) := by
  let := orthogonalSphereAction ρ
  constructor
  · intro h
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨a, Subtype.ext ha⟩)

/-- The oriented model identification commutes with projection. -/
theorem orthogonalSphereQuotientOrientedDiffeomorph_projection
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) (x : S3) :
    (orthogonalSphereQuotientOrientedDiffeomorph ρ hdet hfree).val
        (orthogonalSphereProjection ρ hdet hfree x) =
      (orthogonalRepresentationSpaceFormGroup ρ hdet hfree).projection x := rfl

/-- The actual projection is a smooth local diffeomorphism. -/
theorem orthogonalSphereProjection_isLocalDiffeomorph
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (orthogonalSphereProjection ρ hdet hfree) := by
  let G := orthogonalRepresentationSpaceFormGroup ρ hdet hfree
  let F := (orthogonalSphereQuotientOrientedDiffeomorph ρ hdet hfree).val
  have hcomp : (F.symm : G.Orbit → _) ∘ G.projection =
      orthogonalSphereProjection ρ hdet hfree := by
    funext x
    exact orthogonalSphereQuotientHomeomorph_symm_projection ρ hdet hfree x
  rw [← hcomp]
  exact DifferentialGeometry.isLocalDiffeomorph_comp
    F.symm.isLocalDiffeomorph G.projection_isLocalDiffeomorph


/-- The actual projection is a covering map, independently of the transported
chart description. -/
theorem orthogonalSphereProjection_isCoveringMap
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) :
    IsCoveringMap (orthogonalSphereProjection ρ hdet hfree) := by
  let := orthogonalSphereAction ρ
  obtain ⟨_, _, _, hc, _⟩ := exists_smooth_orthogonalSphereQuotient (n := 3) ρ hfree
  exact hc

/-- Every actual fiber has the cardinality of the original acting group. -/
theorem orthogonalSphereProjection_encard_fiber
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)
    (q : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) :
    {x : S3 | orthogonalSphereProjection ρ hdet hfree x = q}.encard =
      (Nat.card Γ : ℕ∞) := by
  let := orthogonalSphereAction ρ
  obtain ⟨_, _, _, _, hcard⟩ := exists_smooth_orthogonalSphereQuotient (n := 3) ρ hfree
  exact hcard q

/-- The actual projection preserves the outward sphere orientation and the
quotient orientation received from the existing space-form construction. -/
theorem orthogonalSphereProjection_positive
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1) (x : S3) :
    Orientation.map (Fin 3)
        ((orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
        ((sphereOrientation 3 (by decide)).orientation x) =
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation.orientation
        (orthogonalSphereProjection ρ hdet hfree x) := by
  let G := orthogonalRepresentationSpaceFormGroup ρ hdet hfree
  let F := (orthogonalSphereQuotientOrientedDiffeomorph ρ hdet hfree).val
  let p := orthogonalSphereProjection ρ hdet hfree
  let hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  let L := (F.mfderivToContinuousLinearEquiv (by simp) (p x)).toLinearEquiv
  have hlin : (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.trans L =
      (G.projection_isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 3) F (p x) (mfderiv (𝓡 3) (𝓡 3) p x v) =
      mfderiv (𝓡 3) (𝓡 3) G.projection x v
    rw [← mfderiv_comp_apply x (F.mdifferentiable (by simp) _) (hp.mdifferentiable (by simp) _) v]
    rfl
  apply (Orientation.map (Fin 3) L).injective
  erw [DifferentialGeometry.VectorBundle.map_orientation_trans_between, hlin,
    G.projection_positive]
  exact ((orthogonalSphereQuotientOrientedDiffeomorph ρ hdet hfree).property (p x)).symm

end
end IndexTheory
