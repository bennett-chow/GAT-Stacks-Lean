import IndexTheory.Index.OriginalDeterminantNegativeIndex4
import IndexTheory.Index.SuppliedNegativeHodge4
import Mathlib.Tactic.Linter

/-! Actual consumer for the original target data. For the SAME supplied fundamental
class `u` of a negative definite form, the checked supplied-u orientation discharges the
chart calibration premise of the determinant index adapter. The selected spin-frame
positivity `hvol` relative to that orientation and the UNSQUARED reference-curvature image
remain explicit; neither characteristic realization nor nonpositivity is inferred. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.ActualSuppliedDeterminantIndexConsumer4
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer
open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open IndexTheory.SpinCIndex.NaturalIntegralPairing4 IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralTangentChartOrientation4

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

local notation "I₄" => 𝓘(ℝ, Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I₄ M := inferInstance
private local instance : T2Space (TangentBundle I₄ M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For the original negative definite form and the SAME supplied class `u`, one
orientation calibrated to `u` makes the genuine positive H1 Dirac operator of every
compatible spin-c datum Fredholm with `8 * index = Q(c₁, c₁) + rank`, where `c₁` is
the independently constructed integral determinant class. -/
theorem actual_supplied_u_determinant_index
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hu : Donaldson.IsFundamentalClass4 u)
    (hneg : Donaldson.PositiveDefinite (-Donaldson.intersectionForm u)) :
    ∃ o : ManifoldOrientation I₄ M 4, IntegralTangentChartCalibration4 o u ∧
      ∀ (g : SmoothRiemannianMetric I₄ M) {ι : Type*} {C : SpinCCocycle4 I₄ M ι}
        (q : ι → ∀ x : M, MetricTangentCoframe g x)
        (hm : MatchesMetricCoframes (C := C) g q)
        (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
          (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
          (C.baseSet i))
        (A : SpinCConnectionForms4 C)
        (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
        (hLC : ∀ i, ∀ x ∈ C.baseSet i,
          A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
        {J : Type*} [Fintype J]
        (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
        (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
        (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
        (_hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
        (_hrefimage :
          let Aref := BundleDiracComposition4.geometricForms g q hm hq
          let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
          Spin4.DeterminantDeRhamImage4.realImage C =
            closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
              ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed
                g q hm hq Aref RAref⟩),
        let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
          g q A hm hq hA hLC
        IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
          8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
            Donaldson.intersectionForm u (Spin4.DeterminantIntegralClass4.firstChernClass C)
              (Spin4.DeterminantIntegralClass4.firstChernClass C) +
              (Module.finrank ℤ (Donaldson.IntegralH2 M) : ℤ) := by
  obtain ⟨o, hc, -, -, -⟩ := SuppliedNegativeHodge4.exists_negative_analytic_orientation u hu hneg
  exact ⟨o, hc, fun g _ _ q hm hq A hA hLC _ _ ρ a b ha hb hvol hrefimage =>
    OriginalDeterminantNegativeIndex4.original_determinant_negative_index
      g q hm hq A hA hLC ρ a b ha hb o hvol u hu hneg hc hrefimage⟩

end IndexTheory.Index.ActualSuppliedDeterminantIndexConsumer4
#lint- only unusedArguments simpNF checkType synTaut
