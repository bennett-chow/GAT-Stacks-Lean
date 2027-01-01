import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import SpinCIndex.evidence.ProPrimaryConnectionRegularityConsumer
import SpinCIndex.evidence.ProFiniteH1ChartsConsumer
import SpinCIndex.evidence.ProSuppliedIndexConsumer

/-! Assemble the actual index formula from primary smooth tangent-spin-c
inputs. Original frame regularity, compatible metric structures, compact
completeness and finite chart data are constructed internally. The conclusion
exhibits an original H1 realization; it does not identify a separately supplied
realization on another carrier. No heat or index conclusion is an input. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPrimaryIndexConsumer
open ProSuppliedConnectionConsumer ProPublishedChernWeilIndexConsumer
open ProPublishedEnergySpacesConsumer

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : SigmaCompactSpace M := inferInstance
private local instance : BoundarylessManifold I M := inferInstance
private local instance : T2Space (TangentBundle I M) := inferInstance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable (g : SmoothRiemannianMetric I M)
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section CompatibleMetric
variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) (fun p : M => TangentSpace I p)]

/-- The literal Fredholm and integral conclusions on an exhibited original
finite-partition H1 carrier. This is a conclusion, never a primary hypothesis. -/
def PrimaryIndexResult
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    (o : ManifoldOrientation I M 4) :
    Prop :=
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity s I M Set.univ,
      ∃ ha : ∀ k : s, tsupport (ρ k) ⊆ (chartAt H (k : M)).source,
      ∃ hb : ∀ k : s, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (k : M)),
    IsFredholm (positiveH1Dirac C A g q hm RA ρ (fun k => k) (fun k => k) ha hb) ∧
      ((positiveH1Dirac C A g q hm RA ρ (fun k => k) (fun k => k) ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
            (suppliedFirstChernForm g q hm hq A RA) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g)

private theorem compatible_inputs_index_formula (hEnorm : IsMetricNorm g)
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    PrimaryIndexResult g q hm hq A hA hLC o := by
  dsimp only [PrimaryIndexResult]
  obtain ⟨s, ρ, ha, hb⟩ := ProFiniteH1ChartsConsumer.exists_finite_H1_chart_partition C
  refine ⟨s, ρ, ha, hb, ?_⟩
  exact ProSuppliedIndexConsumer.suppliedIndex_integral_chernWeil g hEnorm q hm hq A
    (ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC) ρ (fun k => k) (fun k => k) ha hb hLC o hvol
end CompatibleMetric

/-- Given the original genuine smooth tangent-spin-c presentation, supplied
smooth unitary determinant connection with LC tangent component and absolute
orientation, construct an original H1 realization and prove its index formula. -/
theorem primaryIndex_integral_chernWeil
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    PrimaryIndexResult g q hm hq A hA hLC o := by
  let cg : Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 4))
    (TangentSpace I : M → Type _) := g.toContinuousRiemannianMetric
  let _rb : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4))
    (TangentSpace I : M → Type _) := hnorm.isContinuousRiemannianBundle
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := complete_of_compact
  exact compatible_inputs_index_formula g q hm hq A hnorm hA hLC o hvol

#check @PrimaryIndexResult
#print axioms PrimaryIndexResult
#check @primaryIndex_integral_chernWeil
#print axioms primaryIndex_integral_chernWeil
end IndexTheory.SpinCIndex.ProPrimaryIndexConsumer
