import IndexTheory.SpinCIndex.DiracIndex4
import SpinCIndex.evidence.ProSuppliedCurvatureClassConsumer
import IndexTheory.Topology.DeRhamTwoFormPairing

/-!
# Independence of the original spin-c index from the determinant connection

The closed normalized curvature forms have the same real de Rham class. Their
integrated squares therefore agree by the existing descended wedge pairing.
Applying the proved analytic index formula compares the genuine complex H1
indices. No integral Chern class, signature or supplied fundamental class is
used, and distinct H1 carriers are not identified by this numerical equality.
-/

noncomputable section
open Bundle DifferentialGeometry Set ContinuousLinearMap
open DifferentialGeometry.DifferentialForm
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


/-- The integrated square of the actual normalized determinant curvature is
independent of the supplied smooth unitary connection on the same line. -/
theorem suppliedChernSquare_integral_eq
    (B : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)
    (o : ManifoldOrientation I M 4) :
    integralTopForm g o (DifferentialForm.wedge
      (suppliedFirstChernForm g q hm hq A RA) (suppliedFirstChernForm g q hm hq A RA)) =
    integralTopForm g o (DifferentialForm.wedge
      (suppliedFirstChernForm g q hm hq B RB) (suppliedFirstChernForm g q hm hq B RB)) := by
  let α : (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker :=
    ⟨suppliedFirstChernForm g q hm hq A RA,
      ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq A RA⟩
  let β : (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker :=
    ⟨suppliedFirstChernForm g q hm hq B RB,
      ProDeterminantClosednessConsumer.suppliedFirstChernForm_isClosed g q hm hq B RB⟩
  have hc : closedFormToDeRham 2 α = closedFormToDeRham 2 β :=
    ProSuppliedCurvatureClassConsumer.suppliedFirstChernForm_deRham_eq g q hm hq A B RA RB
  calc
    _ = deRhamTwoFormPairing g o (closedFormToDeRham 2 α) (closedFormToDeRham 2 α) :=
      (deRhamTwoFormPairing_closed g o α α).symm
    _ = deRhamTwoFormPairing g o (closedFormToDeRham 2 β) (closedFormToDeRham 2 β) := by rw [hc]
    _ = _ := deRhamTwoFormPairing_closed g o β β

/-- Changing the smooth determinant connection preserves the independent
complex Fredholm index of the original H1 Dirac realization. Both tangent
connections are the actual Levi–Civita connection for the same metric. -/
theorem spinC_dirac_index_connection_independent4
    (B : SpinCConnectionForms4 C)
    (hA : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hB : B.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞)
    (hLCA : ∀ i, ∀ x ∈ C.baseSet i,
      A.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    (hLCB : ∀ i, ∀ x ∈ C.baseSet i,
      B.tangentForm i x = (BundleDiracComposition4.geometricForms g q hm hq).tangentForm i x)
    {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (o : ManifoldOrientation I M 4)
    (hvol : ∀ j, ∀ x ∈ C.baseSet j, metricVolumeFormAt g o x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)) = 1) :
    let RA := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLCA
    let RB := ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q B hm hq hB hLCB
    (positiveH1Dirac C A g q hm RA ρ a b ha hb).toLinearMap.index =
      (positiveH1Dirac C B g q hm RB ρ a b ha hb).toLinearMap.index := by
  have hleft := spinC_dirac_index_integral4 g q hm hq A hA hLCA ρ a b ha hb o hvol
  have hright := spinC_dirac_index_integral4 g q hm hq B hB hLCB ρ a b ha hb o hvol
  have hsquare := suppliedChernSquare_integral_eq g q hm hq A B
    (ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q A hm hq hA hLCA)
    (ProPrimaryConnectionRegularityConsumer.frameRegularity_of_smoothDeterminant_and_LC
      g q B hm hq hB hLCB) o
  apply Int.cast_injective (α := ℝ)
  rw [hleft.2, hright.2]
  simp only [sub_eq_add_neg, integralTopForm_add_of_compactSpace,
    integralTopForm_neg, integralTopForm_smul]
  rw [hsquare]

end IndexTheory.SpinCIndex
