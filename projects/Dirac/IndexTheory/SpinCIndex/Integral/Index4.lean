import IndexTheory.SpinCIndex.Integral.Pairing4
import SpinCIndex.CanonicalDeterminant.Air.ProUnconditionalPositiveIndex

/-!
# Integral Atiyah–Singer formula for closed spin-c four-manifolds

The public theorem uses the original complex chiral H1 Dirac operator and its
independent kernel-minus-quotient-cokernel index. The integral determinant
class, orientation and supplied positively calibrated fundamental class are
unchanged. No Chern-image, characteristic-number or index identity is assumed.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex
open IndexTheory IndexTheory.SpinCIndex IndexTheory.SpinCIndex.Applications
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

/-- The unconditional integral spin-c index formula for every supplied original
H1 realization and the SAME supplied oriented fundamental class. No simple
connectivity, definiteness, connectedness or nonemptiness assumption is used. -/
theorem spinC_dirac_index_intersection4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt Euclidean4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hcal : IntegralTangentChartOrientation4.IntegralTangentChartCalibration4 o u)
 :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      8 * (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
        Donaldson.intersectionForm u (determinantFirstChernClass C) (determinantFirstChernClass C) - integralSignature u := by
  exact SpinCIndexUnconditionalPositiveIndexConsumer.spinC_dirac_index_intersection4
    g q hm hq A hA hLC ρ a b ha hb o hvol u hcal

/-- Smooth primary data produce an original finite-chart H1 realization with
its genuine complex Fredholm index and the integral spin-c formula. The actual
partition and its support witnesses are returned, not assumed to exist. -/
theorem spinC_dirac_index_intersection4_exists_realization
    (o : ManifoldOrientation I₄ M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hcal : IntegralTangentChartOrientation4.IntegralTangentChartCalibration4 o u) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity s I₄ M Set.univ,
      ∃ ha : ∀ k : s, tsupport (ρ k) ⊆ (chartAt Euclidean4 (k : M)).source,
      ∃ hb : ∀ k : s, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (k : M)),
    IsFredholm (positiveH1Dirac C A g q hm RA ρ (fun k => k) (fun k => k) ha hb) ∧
      8 * (positiveH1Dirac C A g q hm RA ρ (fun k => k) (fun k => k) ha hb).toLinearMap.index =
        Donaldson.intersectionForm u (determinantFirstChernClass C)
          (determinantFirstChernClass C) - integralSignature u := by
  dsimp only
  have hcharts :=
    ProFiniteH1ChartsConsumer.exists_finite_H1_chart_partition (H := Euclidean4)
      (I := I₄) (M := M) (ι := ι) C
  rcases hcharts with ⟨s, ρ, ha, hb⟩
  refine ⟨s, ρ, ha, hb, ?_⟩
  exact spinC_dirac_index_intersection4
    g q hm hq A hA hLC ρ (fun k => k) (fun k => k) ha hb o hvol u hcal

end IndexTheory.SpinCIndex
