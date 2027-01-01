import IndexTheory.SpinCIndex.DiracIndex4
import IndexTheory.SpinCIndex.Applications.NaturalIntegralPairing4
import IndexTheory.SpinCIndex.Applications.IntegralSignatureCalibration4
import SpinCIndex.evidence.ProSuppliedCurvatureClassConsumer

/-!
# Original spin-c index from the natural unsquared Chern-image boundary

The actual positive calibration supplies the original fundamental-class,
full pairing, integration and signature comparisons. Only the unsquared
natural image of the independently supplied integral class remains explicit.
These conditional applications do not construct that class from the line,
and are not the reserved unconditional natural determinant-class theorem.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.Applications
open IndexTheory IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer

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

variable (g : SmoothRiemannianMetric I₄ M)
  {ι : Type*} {C : SpinCCocycle4 I₄ M ι}
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable
  (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
  (hLC : ∀ i, ∀ x ∈ C.baseSet i,
    A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)

open ProSignatureCarrierConsumer
open DifferentialGeometry.DifferentialForm
open scoped TensorProduct

open NaturalIntegralPairing4 IntegralSignatureCalibration4
open IntegralTangentChartOrientation4

/-- The original Fredholm index has both formulas from the actual UNSQUARED
coefficient image at the supplied connection. No pairing, signature, analytic
normalization or fundamental-class predicate is assumed separately. -/
theorem spinC_dirac_index_intersection_of_natural_image4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (cL : Donaldson.IntegralH2 M)
    (hcal : IntegralTangentChartCalibration4 o u)
    (himage :
      let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
        g q A hm hq hA hLC
      integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] cL) = IndexTheory.DeRham.deRhamHom 2
        (closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq A RA,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩)) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    And (IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb)) (And
      (((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
            (suppliedFirstChernForm g q hm hq A RA) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g))
      (8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u)) := by
  let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
    g q A hm hq hA hLC
  let α : (exteriorDerivativeLinearMap (IM := I₄) (M := M) 2).ker :=
    ⟨suppliedFirstChernForm g q hm hq A RA,
      ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩
  have hChern := integral_wedge_eq_intersection_of_natural_images4
    g o u hcal cL cL α α himage himage
  have hSignature := (integralSignature_eq_metricPontryagin4 g o u hcal).2.2
  have hindex := spinC_dirac_index_integral4 g q hm hq A hA hLC ρ a b ha hb o hvol
  refine ⟨hindex.1, hindex.2, ?_⟩
  have hk := hindex.2
  simp only [sub_eq_add_neg, integralTopForm_add_of_compactSpace,
    integralTopForm_smul, integralTopForm_neg] at hk
  have hreal : (8 : ℝ) *
      ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
      (Donaldson.intersectionForm u cL cL : ℝ) - (integralSignature u : ℝ) := by
    linarith [hChern]
  exact_mod_cast hreal

/-- A single UNSQUARED reference-connection image suffices for every smooth
unitary connection on the SAME determinant line. Only its real curvature class
is transported; no equality of integral classes is inferred from real images. -/
theorem spinC_dirac_index_intersection_of_natural_reference_image4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (cL : Donaldson.IntegralH2 M)
    (hcal : IntegralTangentChartCalibration4 o u)
    (hrefimage :
      let Aref := BundleDiracComposition4.geometricForms g q hm hq
      let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
      integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] cL) = IndexTheory.DeRham.deRhamHom 2
        (closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq Aref RAref,
          ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq Aref RAref⟩)) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    And (IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb)) (And
      (((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
            (suppliedFirstChernForm g q hm hq A RA) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g))
      (8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u cL cL - integralSignature u)) := by
  let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
    g q A hm hq hA hLC
  let Aref := BundleDiracComposition4.geometricForms g q hm hq
  let RAref := BundleDiracComposition4.geometricForms_regularity g q hm hq
  apply spinC_dirac_index_intersection_of_natural_image4
    g q hm hq A hA hLC ρ a b ha hb o hvol u cL hcal
  change integralRealSmoothMap I₄ ((1 : ℝ) ⊗ₜ[ℤ] cL) = IndexTheory.DeRham.deRhamHom 2
    (closedFormToDeRham 2 ⟨suppliedFirstChernForm g q hm hq A RA,
      ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩)
  rw [ProSuppliedCurvatureClassConsumer.suppliedFirstChernForm_deRham_eq g q hm hq A Aref RA RAref]
  exact hrefimage

end IndexTheory.SpinCIndex.Applications
