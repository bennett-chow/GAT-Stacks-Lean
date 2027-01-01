import IndexTheory.SpinCIndex.Applications.IntegralSimplexBoundaryLocalization
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-!
# An actual dimension drop preserving the coefficient-one simplex

The original connecting map, the radial retraction of the punctured simplex,
the boundary's actual point-local projection, and the opposite-face local
isomorphism lower dimension and carry the SAME coordinate simplex class to
the lower-dimensional one. No generator or degree identity is an input.
-/
noncomputable section
open CategoryTheory Set ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology Convexity.StdSimplex
namespace IndexTheory.SpinCIndex.IntegralCoordinateDimensionDrop
open IntegralSingularRelativeSimplex IntegralCoordinateSimplex IntegralSimplexFaceNeighborhood
open IntegralSimplexBoundaryPuncture IntegralSimplexBoundaryLocalization

private theorem coordinate_contractible (n : ℕ) :
    ContractibleSpace (coordinateSet ℝ (Fin (n + 2))) :=
  (convex_coordinateSet ℝ (Fin (n + 2))).contractibleSpace
    ⟨coordinateBarycenter.val, coordinateBarycenter.property⟩

private theorem boundaryToPoint_class (n : ℕ) :
    integralRelativeHomologyMap (n + 1) (.id _)
      (show MapsTo (ContinuousMap.id _) (Simplex.boundary (Fin (n + 2)))
        ({coordinateBarycenter}ᶜ : Set _) from fun _ hx => Simplex.boundary_ne_barycenter hx)
      (coordinateBoundaryClass n) = coordinatePointClass n := by
  unfold coordinateBoundaryClass coordinatePointClass
  exact relativeSimplexClass_map n (.id _) _ _ _ _ _ rfl

def coordinatePointToBoundary (n : ℕ) :
    integralLocalHomology (n + 2) (coordinateBarycenter : coordinateSet ℝ (Fin (n + 3))) ≃ₗ[ℤ]
      integralSingularHomology (n + 1) (Simplex.boundary (Fin (n + 3))) := by
  letI := coordinate_contractible (n + 1)
  exact (integralRelativeConnectingEquivOfContractible (n + 1) (by omega)
    ({coordinateBarycenter}ᶜ : Set _)).trans
      (integralSingularHomologyHomotopyEquiv (n + 1)
        (Simplex.radialHomotopyEquiv (I := Fin (n + 3))))

theorem coordinatePointToBoundary_class (n : ℕ) :
    coordinatePointToBoundary n (coordinatePointClass (n + 1)) =
      moduleHomologyClass ((integralSingularChains (Simplex.boundary (Fin (n + 3)))).sc (n + 1))
        (coordinateBoundaryCycle (n + 1)) := by
  let e := integralSingularHomologyHomotopyEquiv (n + 1)
    (Simplex.radialHomotopyEquiv (I := Fin (n + 3)))
  change e (integralRelativeConnecting (n + 1) ({coordinateBarycenter}ᶜ : Set _)
    (coordinatePointClass (n + 1))) = _
  apply e.symm.injective
  erw [e.symm_apply_apply]
  have h := LinearMap.congr_fun (integralRelativeConnecting_natural (n + 1) (.id _)
    (show MapsTo (ContinuousMap.id _) (Simplex.boundary (Fin (n + 3)))
      ({coordinateBarycenter}ᶜ : Set _) from fun _ hx => Simplex.boundary_ne_barycenter hx))
    (coordinateBoundaryClass (n + 1))
  simp only [LinearMap.comp_apply] at h
  rw [boundaryToPoint_class, connecting_coordinateBoundaryClass] at h
  exact h.symm

private def oppositeFaceLocalEquiv (n : ℕ) :
    integralLocalHomology (n + 1) (coordinateBarycenter : coordinateSet ℝ (Fin (n + 2))) ≃ₗ[ℤ]
      integralLocalHomology (n + 1) (oppositeFaceCenter (n + 1)) :=
  LinearEquiv.ofBijective (integralRelativeHomologyMap (n + 1) (simplexOppositeFace (n + 1))
    (show MapsTo (simplexOppositeFace (n + 1)) ({coordinateBarycenter}ᶜ : Set _)
      ({oppositeFaceCenter (n + 1)}ᶜ : Set _)
      from fun _ hx => (simplexOppositeFace_injective (n + 1)).ne hx))
    (simplexOppositeFace_localHomology_bijective (n + 1) (n + 1) coordinateBarycenter (by
      intro i
      change 0 < (Fintype.card (Fin (n + 2)) : ℝ)⁻¹
      positivity))

def coordinateDimensionDrop (n : ℕ) :
    integralLocalHomology (n + 2) (coordinateBarycenter : coordinateSet ℝ (Fin (n + 3))) ≃ₗ[ℤ]
      integralLocalHomology (n + 1) (coordinateBarycenter : coordinateSet ℝ (Fin (n + 2))) :=
  ((coordinatePointToBoundary n).trans
    (LinearEquiv.ofBijective (integralAbsoluteToRelative (n + 1)
      ({oppositeFaceCenter (n + 1)}ᶜ : Set _))
      (simplexBoundary_absoluteToLocal_bijective n (n + 1) (by omega) (oppositeFaceCenter (n + 1))))).trans
    (oppositeFaceLocalEquiv n).symm

theorem coordinateDimensionDrop_class (n : ℕ) :
    coordinateDimensionDrop n (coordinatePointClass (n + 1)) = coordinatePointClass n := by
  apply (oppositeFaceLocalEquiv n).injective
  change oppositeFaceLocalEquiv n ((oppositeFaceLocalEquiv n).symm
    (integralAbsoluteToRelative (n + 1) ({oppositeFaceCenter (n + 1)}ᶜ : Set _)
      (coordinatePointToBoundary n (coordinatePointClass (n + 1))))) = _
  rw [LinearEquiv.apply_symm_apply, coordinatePointToBoundary_class]
  exact absoluteToLocal_coordinateBoundaryClass n

theorem coordinatePointClass_generator_succ (n : ℕ)
    (h : Function.Bijective (fun z : ℤ => z • coordinatePointClass n)) :
    Function.Bijective (fun z : ℤ => z • coordinatePointClass (n + 1)) := by
  have he (z : ℤ) : coordinateDimensionDrop n (z • coordinatePointClass (n + 1)) =
      z • coordinatePointClass n := by rw [map_zsmul, coordinateDimensionDrop_class]
  constructor
  · intro z w hzw
    apply h.injective
    exact (he z).symm.trans ((congrArg (coordinateDimensionDrop n) hzw).trans (he w))
  · intro a
    obtain ⟨z, hz⟩ := h.surjective (coordinateDimensionDrop n a)
    exact ⟨z, (coordinateDimensionDrop n).injective ((he z).trans hz)⟩

end IndexTheory.SpinCIndex.IntegralCoordinateDimensionDrop
