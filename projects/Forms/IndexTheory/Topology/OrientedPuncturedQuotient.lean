import IndexTheory.Topology.OrientedOrthogonalPolar
import IndexTheory.Topology.PolarOrientation

/-! # Orientation of the actual punctured Euclidean quotient -/

noncomputable section
open Metric Manifold Set Module DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
namespace IndexTheory

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => sphere (0 : E4) 1
local notation "IR" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)
local notation "U4" => TopologicalSpace.Opens.mk ({0}ᶜ : Set E4) isOpen_compl_singleton
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The actual Euclidean quotient projection carries the restricted standard
orientation to the radial-first quotient orientation. -/
theorem puncturedOrthogonalProjection_radial_positive (x : U4) :
    Orientation.map (Fin 4)
      ((puncturedOrthogonalProjection_radial_isLocalDiffeomorph ρ hdet hfree).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (((ManifoldOrientation.modelSpace (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
        (by simp)).restrictOpen U4).orientation x) =
      (radialOrthogonalSphereQuotientOrientation ρ hdet hfree).orientation
        (((puncturedOrthogonalProjection ρ hdet hfree x).2 : ℝ),
          (puncturedOrthogonalProjection ρ hdet hfree x).1) := by
  let v := (homeomorphUnitSphereProd E4 x).1
  let inv : U4 → ℝ × S3 := fun y => (‖(y : E4)‖, sphereDirection v (y : E4))
  let pinv : E4 → ℝ × S3 := fun y => (‖y‖, sphereDirection v y)
  let p := orthogonalSphereProjection ρ hdet hfree
  let P : U4 → ℝ × (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier := fun y =>
    (((puncturedOrthogonalProjection ρ hdet hfree y).2 : ℝ),
      (puncturedOrthogonalProjection ρ hdet hfree y).1)
  have hp := radialSphereInverse_isLocalDiffeomorphAt v (x : E4) x.2
  have hsub := isLocalDiffeomorph_subtype_val (I := 𝓡 4) U4 x
  have hi : IsLocalDiffeomorphAt (𝓡 4) IR ∞ inv x := hsub.comp IR (ℝ × S3) hp
  have hq := orthogonalSphereProjection_radial_isLocalDiffeomorph ρ hdet hfree (inv x)
  have heq : P = Prod.map (id : ℝ → ℝ) p ∘ inv := by
    funext y
    apply Prod.ext
    · exact puncturedOrthogonalProjection_radius ρ hdet hfree y
    · change p ((homeomorphUnitSphereProd E4 y).1) = p (sphereDirection v (y : E4))
      congr 1
      apply Subtype.ext
      rw [homeomorphUnitSphereProd_apply_fst_coe, coe_sphereDirection v y.2]
  let A : E4 ≃ₗ[ℝ] (ℝ × E3) := (hp.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let B : E4 ≃ₗ[ℝ] (ℝ × E3) := (hi.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let C : (ℝ × E3) ≃ₗ[ℝ] (ℝ × E3) :=
    (hq.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let D : E4 ≃ₗ[ℝ] (ℝ × E3) :=
    ((puncturedOrthogonalProjection_radial_isLocalDiffeomorph ρ hdet hfree).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hBA : B = A := by
    apply LinearEquiv.ext
    intro w
    change mfderiv (𝓡 4) IR (pinv ∘ (Subtype.val : U4 → E4)) x w =
      mfderiv (𝓡 4) IR pinv (x : E4) w
    have hh := mfderiv_comp_apply x (hp.mdifferentiableAt (by simp))
      (hsub.mdifferentiableAt (by simp)) w
    rw [mfderiv_subtype_val] at hh
    exact hh
  have hD : D = B.trans C := by
    apply LinearEquiv.ext
    intro w
    change mfderiv (𝓡 4) IR P x w =
      mfderiv IR IR (Prod.map (id : ℝ → ℝ) p) (inv x)
        (mfderiv (𝓡 4) IR inv x w)
    rw [heq]
    exact mfderiv_comp_apply x (hq.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp)) w
  change Orientation.map (Fin 4) D (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
    (radialOrthogonalSphereQuotientOrientation ρ hdet hfree).orientation (P x)
  rw [hD, orientation_map_trans_fin, hBA]
  have hA := radialSphereInverse_positive v (x : E4) x.2
  change Orientation.map (Fin 4) A (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation =
    radialSphereOrientation.orientation (inv x) at hA
  rw [hA]
  rw [heq]
  exact orthogonalSphereProjection_radial_positive ρ hdet hfree (inv x)

end IndexTheory
