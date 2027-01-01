import IndexTheory.SpinCIndex.Applications.ComplexThomIntegralTestCycle

/-!
# Literal standard-coordinate calibration of the positive complex local class

The actual oriented parametrization uses precisely x+i*y. Its coefficient-one
simplex represents the independently defined positive local class. Naturality
identifies this class with the original integral model simplex transported by
those same standard coordinates, without an analytic sign convention.
-/

noncomputable section
open CategoryTheory Set DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ComplexPositiveModelCalibration
open IndexTheory.DeRham ComplexThomTestSimplex IntegralParamOrientation
open IntegralSmoothRelativeSimplex IntegralModelSimplex IntegralRelativeSimplexMap

/-- The original coefficient-one model parametrization in the basis (1,i). -/
def standardBallParam : OrientedBallParam 1 complexOrientation where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  closedBall_subset := subset_univ _
  tauMap_mem := fun _ _ => mem_univ _
  toFun := complexCoordinates
  contMDiffOn := complexCoordinates.contDiff.contMDiff.contMDiffOn
  injOn := complexCoordinates.injective.injOn
  isOpen_image := fun _ _ h => complexCoordinates.toHomeomorph.isOpenMap _ h
  orientation_eq := fun y _ => ⟨complexCoordinates, by
    intro v
    rw [mfderiv_eq_fderiv, complexCoordinates.hasFDerivAt.fderiv]
    rfl, complexCoordinates_orientation⟩

theorem complexCoordinates_mapsTo_punctured :
    MapsTo complexCoordinates ({(0 : Fin 2 → ℝ)}ᶜ : Set _) ({(0 : ℂ)}ᶜ : Set ℂ) := by
  intro x hx h
  exact hx (complexCoordinates.injective (h.trans (map_zero _).symm))

theorem standardBallParam_simplex : standardBallParam.simplex =
    (tauSimplex 2).pushforward complexCoordinates complexCoordinates.contDiff.contMDiff := by
  apply SmoothSimplex.ext
  intro t
  rfl

/-- The independent positive local class is the literal standard-coordinate image
of the ORIGINAL integral model simplex, without choosing a sign by integration. -/
theorem positiveLocalClass_eq_standard_image :
    orientedModelLocalClass complexOrientation 0 =
      integralRelativeHomologyMap 2
        (⟨complexCoordinates, complexCoordinates.continuous⟩ : C((Fin 2 → ℝ), ℂ))
        complexCoordinates_mapsTo_punctured (integralModelSimplex 1) := by
  have hz : (0 : ℂ) ∈ standardBallParam.ballImage (1 / 4) :=
    ⟨0, Metric.mem_closedBall_self (by norm_num), map_zero complexCoordinates⟩
  have h := orientedModelLocalClass_eq_of_mem_ball complexOrientation standardBallParam
    (by norm_num) hz
  rw [h]
  unfold integralModelSimplex integralModelPointSimplex
  rw [integralSmoothRelativeClass_map 1 complexCoordinates complexCoordinates.contDiff.contMDiff]
  congr 1

end IndexTheory.SpinCIndex.ComplexPositiveModelCalibration
