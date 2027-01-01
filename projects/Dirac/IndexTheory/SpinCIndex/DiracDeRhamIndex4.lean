import IndexTheory.SpinCIndex.DiracConnectionIndependence4
import SpinCIndex.evidence.ProPontryaginConsumer
import IndexTheory.Analysis.SignaturePontryagin4

/-!
# Spin-c index in terms of the actual real de Rham pairing

Combines the proved chiral Dirac index formula with Ayush's signature theorem
and the established comparison of the two original Pontryagin forms. The class
is the closed normalized determinant curvature in real de Rham cohomology.
Identifying it with the real image of the integral determinant Chern class and
transporting the pairing to a supplied integral fundamental class remain
separate obligations. The standard Euclidean model restriction here is inherited
from the existing signature theorem; the public integral formula is more general.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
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

/-- The real de Rham index formula uses the same original complex H1 Dirac
operator and the actual signature of the real wedge pairing. No numerical
signature identity, Chern-square evaluation or heat/index conclusion is supplied. -/
theorem spinC_dirac_index_deRham4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    let α := closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq A RA,
        ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩
    (8 : ℝ) * ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
      deRhamTwoFormPairing g o α α -
        ((sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
          (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ)) := by
  let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
    g q A hm hq hA hLC
  let c := suppliedFirstChernForm g q hm hq A RA
  let α : (DifferentialForm.exteriorDerivativeLinearMap (IM := I₄) (M := M) 2).ker :=
    ⟨c, ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩
  have hp : metricPontryaginFourForm g = pontryaginForm g o := by
    apply ContMDiffSection.ext
    intro x
    exact ProPontryaginConsumer.metricPontryaginFourForm_eq_pontryaginFormAt g o x
  have hs := deRham_signature_eq_third_integral_pontryaginForm g o
  rw [← hp] at hs
  have hk := (spinC_dirac_index_integral4 g q hm hq A hA hLC ρ a b ha hb o hvol).2
  change ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
    integralTopForm g o ((1 / 8 : ℝ) • DifferentialForm.wedge c c -
      (1 / 24 : ℝ) • metricPontryaginFourForm g) at hk
  simp only [sub_eq_add_neg, integralTopForm_add_of_compactSpace,
    integralTopForm_neg, integralTopForm_smul] at hk
  have hpair := deRhamTwoFormPairing_closed g o α α
  change (8 : ℝ) * ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
    deRhamTwoFormPairing g o (closedFormToDeRham 2 α) (closedFormToDeRham 2 α) - _
  rw [hpair]
  change (8 : ℝ) * ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
    integralTopForm g o (DifferentialForm.wedge c c) - _
  linarith

end IndexTheory.SpinCIndex
