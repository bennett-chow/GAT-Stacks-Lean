import SpinCIndex.evidence.ProPrimaryIndexConsumer

/-!
# Atiyah–Singer index formula for closed spin-c four-manifolds

The operator is the genuine original complex chiral H1 Dirac realization. Its
Fredholmness and curvature integral are proved from smooth geometric data.
No heat kernel, index identity, connectedness or definiteness hypothesis is
supplied. Integral Chern classes and pairing with a supplied fundamental class
belong to the separate topological index theorem, which is not asserted here.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open HermitianSectionH1 H1Dirac4 VariationWeitzenbock4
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

variable
  (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
  (hLC : ∀ i, ∀ x ∈ C.baseSet i,
    A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)

/-- The four-dimensional spin-c index formula for each supplied original H1
realization. Its independently defined complex Fredholm index is computed from
the curvature of the same supplied determinant connection. The finite partition
specifies this operator's carrier; metric compatibility, completeness and frame
regularity are derived from the primary smooth data. -/
theorem spinC_dirac_index_integral4
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC
    IsFredholm (positiveH1Dirac C A g q hm RA ρ a b ha hb) ∧
      ((positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index : ℝ) =
        integralTopForm g o
          ((1 / 8 : ℝ) • DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
            (suppliedFirstChernForm g q hm hq A RA) -
            (1 / 24 : ℝ) • metricPontryaginFourForm g) := by
  let cg : Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 4))
    (TangentSpace I : M → Type _) := g.toContinuousRiemannianMetric
  let _rb : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4))
    (TangentSpace I : M → Type _) := hnorm.isContinuousRiemannianBundle
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := complete_of_compact
  exact ProSuppliedIndexConsumer.suppliedIndex_integral_chernWeil
    g hnorm q hm hq A
    (ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLC) ρ a b ha hb hLC o hvol

/-- Primary geometric data yield an original H1 realization satisfying the
spin-c index formula. The result exposes the actual finite partition and its
original Fredholm operator; it does not identify a separately supplied carrier. -/
theorem spinC_dirac_index_integral4_exists_realization
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    ProPrimaryIndexConsumer.PrimaryIndexResult g q hm hq A hA hLC o := by
  dsimp only [ProPrimaryIndexConsumer.PrimaryIndexResult]
  obtain ⟨s, ρ, ha, hb⟩ := ProFiniteH1ChartsConsumer.exists_finite_H1_chart_partition C
  exact ⟨s, ρ, ha, hb, spinC_dirac_index_integral4
    g q hm hq A hA hLC ρ (fun k => k) (fun k => k) ha hb o hvol⟩

end IndexTheory.SpinCIndex
