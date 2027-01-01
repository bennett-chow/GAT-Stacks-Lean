import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover

/-! # Closed orientable quotients of the round cylinder

This file uses the geometrization edition at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
The final theorem starts with a closed connected oriented manifold and a complete
spherical-product structure. Its alternatives give smooth diffeomorphisms.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open GC.Geometry.SphericalProduct
open scoped Manifold ContDiff

namespace RicciFlowStacksProject.ClosedCylinder
universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (Γ : Subgroup CylinderIsometry)
  (free : ∀ γ ∈ Γ, γ ≠ 1 → ∀ p : SpatialNeckCylinder, cylinderAct γ p ≠ p)
  (orient : ∀ γ ∈ Γ, LinearMap.det (γ.1.toLinearEquiv : E3 →ₗ[ℝ] E3) = lineSign γ.2)

include free orient in
/-- The actual height isometry determines an entire cylinder deck element. -/
-- BEGIN READER height_faithful
theorem height_faithful : Function.Injective (fun γ : Γ => γ.val.2) := by
  intro γ δ h
  apply Subtype.ext
  exact eq_of_line_eq Γ (fun η hη hne => (free_iff_cylinderAct η).mpr (free η hη hne))
    orient γ.property δ.property h
-- END READER height_faithful

include free orient in
/-- All height-reversers in this free orientation-preserving action are
antipodal on the whole round sphere, and reflect the line in a definite point. -/
-- BEGIN READER reflection_and_antipode
theorem reflection_and_antipode {γ : CylinderIsometry} (hγ : γ ∈ Γ)
    (hrev : lineSign γ.2 = -1) :
    ∃ c : ℝ, ∀ p : SpatialNeckCylinder,
      ((cylinderAct γ p).1 : E3) = -(p.1 : E3) ∧ (cylinderAct γ p).2 = 2*c - p.2 := by
  have hA := sphere_eq_neg_of_lineSign_neg Γ
    (fun η hη hne => (free_iff_cylinderAct η).mpr (free η hη hne)) orient hγ hrev
  refine ⟨γ.2 0 / 2, fun p => ⟨?_, ?_⟩⟩
  · rw [cylinderAct_fst, hA]
    rfl
  · rw [cylinderAct_snd, line_apply, hrev]
    ring
-- END READER reflection_and_antipode

variable {Z : Type u} [TopologicalSpace Z] [ChartedSpace E3 Z]

include free orient in
/-- The positive generator exists for a compact Hausdorff quotient presented
by an actual surjective local diffeomorphism with the stated deck orbits. -/
-- BEGIN READER shortest_height_period
theorem shortest_height_period [T2Space Z] [CompactSpace Z]
    (pr : CylinderQuotientPresentation Γ Z) :
    ∃ T : ℝ, 0 < T ∧ translationSubgroup Γ = AddSubgroup.closure {T} := by
  exact exists_least_translation Γ
    (fun η hη hne => (free_iff_cylinderAct η).mpr (free η hη hne)) orient
    (pr.discrete free) pr.infinite
-- END READER shortest_height_period

/-- An arbitrary orientation-preserving screw gives a smooth product
quotient, even if its orthogonal part has infinite order. -/
-- BEGIN READER screw_quotient_product
theorem screw_quotient_product (A : E3 ≃ₗᵢ[ℝ] E3) (T : ℝ)
    (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) (hT : T ≠ 0)
    (pr : CylinderQuotientPresentation (Subgroup.zpowers (A, AffineIsometryEquiv.vaddConst ℝ T))
      Z) : Nonempty (Z ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  exact nonempty_diffeomorph_of_cyclic_presentation A T hA hT pr
-- END READER screw_quotient_product

/-- Distinct height reflections paired with the antipodal map give a
quotient diffeomorphic to the connected sum of two projective spaces. -/
-- BEGIN READER two_reflectors_projective_sum
theorem two_reflectors_projective_sum [IsManifold (𝓡 3) ∞ Z]
    (c₁ c₂ : ℝ) (h : c₁ ≠ c₂) (pr : CylinderQuotientPresentation (dihedralGroup c₁ c₂) Z) :
    Nonempty (Z ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) := by
  exact dihedralCylinderQuotientIsProjectiveSum Z c₁ c₂ h pr
-- END READER two_reflectors_projective_sum

/-- A complete spherical-product structure on a closed connected oriented
manifold gives one of the two explicit diffeomorphism targets. -/
-- BEGIN READER two_closed_cylinder_manifolds
theorem two_closed_cylinder_manifolds (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : GC.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .sphericalProduct) :
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) ∨
    Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u}).Carrier) := by
  obtain ⟨G, ⟨pr⟩, hc | hd⟩ :=
    exists_classified_presentation_of_universalCover sphericalProductUniversalCover P g hg
  · obtain ⟨A, T, hA, hT, rfl⟩ := hc
    exact Or.inl (screw_quotient_product A T hA hT pr)
  · obtain ⟨c₁, c₂, h, rfl⟩ := hd
    exact Or.inr (two_reflectors_projective_sum c₁ c₂ h pr)
-- END READER two_closed_cylinder_manifolds

end RicciFlowStacksProject.ClosedCylinder

#print axioms RicciFlowStacksProject.ClosedCylinder.height_faithful
#print axioms RicciFlowStacksProject.ClosedCylinder.shortest_height_period
#print axioms RicciFlowStacksProject.ClosedCylinder.reflection_and_antipode
#print axioms RicciFlowStacksProject.ClosedCylinder.screw_quotient_product
#print axioms RicciFlowStacksProject.ClosedCylinder.two_reflectors_projective_sum
#print axioms RicciFlowStacksProject.ClosedCylinder.two_closed_cylinder_manifolds
