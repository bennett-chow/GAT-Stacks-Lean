import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import SpinCIndex.evidence.ProPublishedChernWeilIndexConsumer

/-! Chern--Weil index formula for a supplied smooth unitary determinant connection
on the original compatible tangent spin-c presentation. The actual original
complex H1 operator is retained by equality, and the curvature form is that of
its supplied line connection. The geometric presentation, LC identification,
finite H1 chart data and supplied absolute orientation remain explicit. -/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedIndexConsumer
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
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ k, tsupport (ρ k) ⊆ (chartAt H (a k)).source)
  (hb : ∀ k, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (b k)))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

include hEnorm in
/-- The genuine supplied complex H1 Dirac operator is Fredholm and has the
Chern--Weil index integral of its own normalized determinant curvature. -/
theorem suppliedIndex_integral_chernWeil
    (hLC : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
            (suppliedFirstChernForm g q hm hq A RA) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  have hindex := actualIndex_integral_chernWeil g hEnorm q hm hq
    (suppliedPerturbation g q hm hq A RA) ρ a b ha hb o hvol
  have hD := suppliedPositiveH1Dirac_eq g q hm hq A RA ρ a b ha hb hLC
  dsimp only [positiveDirac] at hindex
  dsimp only [suppliedFirstChernForm]
  rw [← hD] at hindex
  exact hindex

#check @suppliedIndex_integral_chernWeil
#print axioms suppliedIndex_integral_chernWeil
end IndexTheory.SpinCIndex.ProSuppliedIndexConsumer
