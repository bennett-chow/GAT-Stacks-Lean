import IndexTheory.Index.PhysicalExteriorFlux4
import IndexTheory.Index.StarContractionFlux4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalFluxFrameIdentity4
open ComplexTwoFormContraction4 PhysicalHodgeStarL2 SmoothRealCovectorSharp4 PhysicalExteriorFlux4
open StarContractionFlux4 OneTwoWedgeFlux4 PhysicalExteriorWedgeEnergy4 ActualExteriorSquarePrimitive4

open MetricComplexTwoForm4 MetricTwoFormRange4 MetricComplexCotangent
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- Every fixed containing spin chart computes the physical star-exterior
coefficients before differentiating; no selected index is differentiated. -/
theorem starExteriorForm_coordinates
    (α : SmoothRealOneForm (I := I) (M := M)) (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    coordinates (fun j => ((q i x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single j 1)) (starExteriorForm C g q hm hq α x) =
    starOperator (imaginaryCoordinates (realExterior α x)
      (fun j => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))) := by
  rw [← tangentCoordinatesEquiv_apply]
  rw [← localTriv_fiberEquiv C g q hm i x hx]
  have hs : fiberEquiv C g q x (starExteriorForm C g q hm hq α x) =
      starSection C (fullExterior C g q hm hq α) x :=
    (fiberEquiv C g q x).apply_symm_apply _
  rw [hs]
  change action (C.transition (C.indexAt x) i x)
    (starOperator (fullExterior C g q hm hq α x)) = _
  rw [← starOperator_action]
  change starOperator (((complexCore C).localTriv i
    ⟨x,fiberEquiv C g q x (imaginaryExterior α x)⟩).2) = _
  rw [localTriv_fiberEquiv C g q hm i x hx,tangentCoordinatesEquiv_apply]
  congr 1

/-- The actual global flux has precisely the normalized alpha-wedge-dalpha
coefficients in every containing oriented metric frame. -/
theorem fluxSection_coordinates
    (α : SmoothRealOneForm (I := I) (M := M)) (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    (fun j => ((q i x).toContinuousLinearEquiv g)
      (fluxSection C g q hm hq Q α x) j) =
    fluxCoordinates (exactExteriorPrimitive α x)
      (fun j => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  have h := contraction_eq_wedge_flux
    (DifferentialForm.ofCotangent (fun y => α y) α.contMDiff x)
    (realExterior α x) (starExteriorForm C g q hm hq α x)
    (fun j => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))
    (starExteriorForm_coordinates C g q hm hq α i x hx)
  have ha : metricCovectorSharp g x (α x) =
      ∑ j : Fin 4, α x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) •
        ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1) :=
    metricCovectorSharp_eq_sum x (α x) (q i x)
  ext j
  change ((q i x).toContinuousLinearEquiv g)
    (metricCovectorSharp g x (fluxCovector C g q hm hq Q α x)) j = _
  rw [metricCovectorSharp_coframe]
  change imaginaryContraction (starExteriorForm C g q hm hq α x)
    (metricCovectorSharp g x (α x))
    (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) = _
  rw [ha]
  exact congrFun h j
end IndexTheory.Index.PhysicalFluxFrameIdentity4
#print axioms IndexTheory.Index.PhysicalFluxFrameIdentity4.fluxSection_coordinates
#lint- only unusedArguments simpNF synTaut
