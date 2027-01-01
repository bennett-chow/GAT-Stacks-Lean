import Continuation.DeterminantTransgression.Donor.SuppliedCurvatureClass
import Continuation.DeterminantTransgression.Donor.PrimaryConnectionRegularity

/-! Generic consumers of the actual connection difference, its primitive and class equality. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4 IndexTheory.Index.SmoothDPlus4
open IndexTheory.SpinCIndex.ProUnitaryDifferenceConsumer
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProSuppliedTransgressionConsumer
open IndexTheory.SpinCIndex.ProSuppliedCurvatureClassConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open scoped Manifold ContDiff

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A B : SpinCConnectionForms4 C)
  (RA : SpinCFrameRegularity4 A g q) (RB : SpinCFrameRegularity4 B g q)

example :
    suppliedFirstChernForm g q hm hq A RA - suppliedFirstChernForm g q hm hq B RB =
      (-(1 / (2 * Real.pi)) : ℝ) • realExterior (realDeterminantDifference g q A B RA RB) :=
  suppliedFirstChernForm_sub g q hm hq A B RA RB

example :
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq A RA, suppliedFirstChernForm_isClosed g q hm hq A RA⟩ =
    closedFormToDeRham 2
      ⟨suppliedFirstChernForm g q hm hq B RB, suppliedFirstChernForm_isClosed g q hm hq B RB⟩ :=
  suppliedFirstChernForm_deRham_eq g q hm hq A B RA RB
