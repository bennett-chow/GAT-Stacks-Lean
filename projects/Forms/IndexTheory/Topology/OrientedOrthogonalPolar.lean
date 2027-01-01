import IndexTheory.Topology.OrientedOrthogonalAnnulus
import DifferentialGeometry.Topology.Manifold.SpherePolarCoordinates
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Smoothness of the actual Euclidean quotient projection -/

noncomputable section
open Metric Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "U4" => (TopologicalSpace.Opens.mk ({0}ᶜ : Set E4) isOpen_compl_singleton)
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The actual polar quotient map is locally a diffeomorphism for the ordinary
Euclidean smooth structure on the punctured domain. -/
theorem puncturedOrthogonalProjection_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, E4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : U4 => ((puncturedOrthogonalProjection ρ hdet hfree x).1,
        ((puncturedOrthogonalProjection ρ hdet hfree x).2 : ℝ))) := by
  intro x
  let v := (homeomorphUnitSphereProd E4 x).1
  let φ := (spherePolarChart (n := 3) v).symm
  let p := orthogonalSphereProjection ρ hdet hfree
  have hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ φ (x : E4) :=
    φ.isLocalDiffeomorphAt _ _ ∞ x.2
  have hsub := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E4)) U4 x
  have hfirst := hsub.comp (K := (𝓡 3).prod 𝓘(ℝ, ℝ)) (P := S3 × ℝ) hφ
  have hfull := hfirst.comp (K := (𝓡 3).prod 𝓘(ℝ, ℝ))
    (P := (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ)
    (orthogonalSphereProjection_prod_isLocalDiffeomorph ρ hdet hfree (φ (x : E4)))
  have heq : (fun y : U4 => ((puncturedOrthogonalProjection ρ hdet hfree y).1,
        ((puncturedOrthogonalProjection ρ hdet hfree y).2 : ℝ))) =
      Prod.map p (id : ℝ → ℝ) ∘ (φ ∘ (Subtype.val : U4 → E4)) := by
    funext y
    apply Prod.ext
    · change p ((homeomorphUnitSphereProd E4 y).1) = p (sphereDirection v (y : E4))
      congr 1
      apply Subtype.ext
      rw [homeomorphUnitSphereProd_apply_fst_coe, coe_sphereDirection v y.2]
    · exact puncturedOrthogonalProjection_radius ρ hdet hfree y
  rw [heq]
  exact hfull

/-- The same actual Euclidean quotient map in radial-first order. -/
theorem puncturedOrthogonalProjection_radial_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℝ, E4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun x : U4 => (((puncturedOrthogonalProjection ρ hdet hfree x).2 : ℝ),
        (puncturedOrthogonalProjection ρ hdet hfree x).1)) :=
  isLocalDiffeomorph_comp
    (Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ, ℝ)
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier ℝ ∞).isLocalDiffeomorph
    (puncturedOrthogonalProjection_isLocalDiffeomorph ρ hdet hfree)

end IndexTheory
