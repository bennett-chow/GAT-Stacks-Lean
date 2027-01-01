import SpinCIndex.evidence.ProDeterminantClosednessConsumer
import SpinCIndex.evidence.ProSuppliedTransgressionConsumer
import IndexTheory.Topology.DeRhamClass

/-! Connection independence in the existing de Rham cohomology of the manifold.
The integral first Chern class and its real coefficient comparison are not
introduced or identified by this theorem. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.SmoothDPlus4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProSuppliedCurvatureClassConsumer
open ProUnitaryDifferenceConsumer ProSuppliedConnectionConsumer ProPublishedChernFormConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A B : SpinCConnectionForms4 C)
  (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)

open DifferentialForm ProDeterminantClosednessConsumer ProSuppliedTransgressionConsumer

/-- The actual closed normalized curvature forms of two supplied unitary
connections define the same class in the existing de Rham cohomology. -/
theorem suppliedFirstChernForm_deRham_eq :
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq A RA, suppliedFirstChernForm_isClosed g q hm hq A RA⟩ =
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq B RB, suppliedFirstChernForm_isClosed g q hm hq B RB⟩ := by
  apply (closedFormToDeRham_eq_iff 1 _ _).2
  exact suppliedFirstChernForm_sub_isExact g q hm hq A B RA RB

#check @suppliedFirstChernForm_deRham_eq
#print axioms suppliedFirstChernForm_deRham_eq
end IndexTheory.SpinCIndex.ProSuppliedCurvatureClassConsumer
