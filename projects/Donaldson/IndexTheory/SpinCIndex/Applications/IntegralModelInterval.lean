import IndexTheory.SpinCIndex.Applications.IntegralSimplexConnecting
import IndexTheory.SpinCIndex.Applications.IntegralModelSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractibleCoverOne
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OneDimensionalSphere
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TwoPointReducedZero
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy

/-!
# The coefficient-one model interval is an integral primitive generator

The coordinate is the ORIGINAL relative connecting map followed by the SAME
radial deformation retraction, augmentation-kernel identification, and actual
two-point H0 coordinate. It sends the fixed model interval to +1. No abstract
choice of generator, real coefficient comparison, or integration is used.
This is the dimension-one base case; the dimension-four model remains open.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set Metric ContinuousMap Module
open DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralModelInterval
open IntegralSimplexConnecting IntegralSmoothRelativeSimplex IntegralModelSimplex

private abbrev V := Fin 1 → ℝ
private abbrev A := ({0}ᶜ : Set V)
private def plusPoint : A := ⟨fun _ => 1, by intro h; have := congrFun h 0; norm_num at this⟩
private def minusPoint : A := ⟨fun _ => -1, by intro h; have := congrFun h 0; norm_num at this⟩
private def minusUnit : sphere (0 : V) 1 := ⟨fun _ => -1, by simp⟩
private theorem hd : finrank ℝ V = 1 := by simp [V]
private instance : Finite (sphere (0 : V) 1) := oneDimUnitSphere_finite hd minusUnit
private def sphereCoordinates := oneDimUnitSphereEquivBool hd minusUnit

def integralModelIntervalCoordinate : integralLocalHomology 1 (0 : Fin 1 → ℝ) ≃ₗ[ℤ] ℤ :=
  (((integralRelativeConnectingZeroKernelEquiv A).trans
    (integralZeroMapKernelReducedEquiv (singularSubspaceInclusion A))).trans
      (integralReducedZeroHomotopyEquiv (puncturedSpaceSphereHomotopyEquiv V))).trans
        (integralTwoPointReducedZeroEquiv sphereCoordinates)

private theorem coordinate_apply (a : integralLocalHomology 1 (0 : V)) :
    integralModelIntervalCoordinate a = integralZeroTwoCoordinates sphereCoordinates
      (integralSingularHomologyMap 0 (puncturedSpaceSphereHomotopyEquiv V).toFun
        (integralRelativeConnecting 0 A a)) true := by
  rfl

private theorem endpoint_face_zero (x : stdSimplexAff 0) :
    ((tauSimplex 1).face 0).1 x = (plusPoint : V) := by
  funext i
  fin_cases i
  simp [tauSimplex_face_apply, tauMap, faceMap_zero, slantCoord, plusPoint]

private theorem endpoint_face_one (x : stdSimplexAff 0) :
    ((tauSimplex 1).face 1).1 x = (minusPoint : V) := by
  funext i
  fin_cases i
  change tauMap 1 (faceMap (Fin.succ (0 : Fin 1)) x) 0 = -1
  rw [faceMap_succ]
  simp [tauMap, zeroCoord]

private theorem modelFaces : ∀ (i : Fin 2) x, ((tauSimplex 1).face i).1 x ∈ A := by
  intro i x
  fin_cases i
  · change ((tauSimplex 1).face 0).1 x ∈ A
    rw [endpoint_face_zero]
    exact plusPoint.property
  · change ((tauSimplex 1).face 1).1 x ∈ A
    rw [endpoint_face_one]
    exact minusPoint.property

private theorem connecting_model :
    integralRelativeConnecting 0 A (integralModelSimplex 0) =
      integralZeroChainClass (integralVertexChain plusPoint) -
        integralZeroChainClass (integralVertexChain minusPoint) := by
  change integralRelativeConnecting 0 A (integralSmoothRelativeClass 0 A (tauSimplex 1) modelFaces) = _
  rw [integralRelativeConnecting_integralSmoothRelativeClass]
  change integralZeroChainClass (integralSmoothBoundaryChain 0 A (tauSimplex 1) modelFaces) = _
  let x : stdSimplexAff 0 := ⟨0, by simp [stdSimplexAff]⟩
  rw [integralSmoothBoundaryChain_zero A (tauSimplex 1) modelFaces x, map_sub]
  have hp : (⟨((tauSimplex 1).face 0).1 x, modelFaces 0 x⟩ : A) = plusPoint :=
    Subtype.ext (endpoint_face_zero x)
  have hm : (⟨((tauSimplex 1).face 1).1 x, modelFaces 1 x⟩ : A) = minusPoint :=
    Subtype.ext (endpoint_face_one x)
  rw [hp, hm]

private theorem radial_plus : (puncturedSpaceSphereHomotopyEquiv V).toFun plusPoint = -minusUnit := by
  apply Subtype.ext
  rw [puncturedSpaceSphereHomotopyEquiv_apply]
  simp [plusPoint, minusUnit]
  ext i
  norm_num

private theorem radial_minus : (puncturedSpaceSphereHomotopyEquiv V).toFun minusPoint = minusUnit := by
  apply Subtype.ext
  rw [puncturedSpaceSphereHomotopyEquiv_apply]
  simp [minusPoint, minusUnit]

private theorem coordinate_minus : sphereCoordinates minusUnit = false := by
  exact sphereCoordinates.apply_symm_apply false

private theorem coordinate_plus : sphereCoordinates (-minusUnit) = true := by
  exact sphereCoordinates.apply_symm_apply true

theorem integralModelIntervalCoordinate_model : integralModelIntervalCoordinate (integralModelSimplex 0) = 1 := by
  rw [coordinate_apply, connecting_model, map_sub,
    integralZeroChainClass_map, integralZeroChainClass_map,
    integralVertexChain_map, integralVertexChain_map, radial_plus, radial_minus, map_sub]
  change integralZeroTwoCoordinates sphereCoordinates
    (integralZeroChainClass (integralVertexChain (-minusUnit))) true -
    integralZeroTwoCoordinates sphereCoordinates
      (integralZeroChainClass (integralVertexChain minusUnit)) true = 1
  rw [integralZeroTwoCoordinates_vertex, integralZeroTwoCoordinates_vertex,
    coordinate_plus, coordinate_minus]
  norm_num

/-- The index `0` denotes the model in dimension `0 + 1 = 1`. -/
theorem integralModelSimplex_zero_generator :
    Function.Bijective (fun z : ℤ => z • integralModelSimplex 0) := by
  have hmap (z : ℤ) : integralModelIntervalCoordinate (z • integralModelSimplex 0) = z := by
    rw [map_zsmul, integralModelIntervalCoordinate_model]
    exact mul_one z
  constructor
  · intro z w h
    exact (hmap z).symm.trans ((congrArg integralModelIntervalCoordinate h).trans (hmap w))
  · intro a
    exact ⟨integralModelIntervalCoordinate a, integralModelIntervalCoordinate.injective (hmap (integralModelIntervalCoordinate a))⟩

end IndexTheory.SpinCIndex.IntegralModelInterval
