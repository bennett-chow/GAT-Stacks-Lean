import SpinCIndex.evidence.ProPublishedPotentialFieldsConsumer
import SpinCIndex.evidence.ProIntrinsicPotentialMatchConsumer

/-! Full operator match for the constructed original chiral potentials. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open IndexTheory.Index.DeterminantCurvatureVariation4
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProPublishedPotentialBlockConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

open ProPublishedPotentialFieldsConsumer ProCocycleColumnConsumer
open ProLocalPotentialMatchConsumer ProChiralAlgebraConsumer ProPairedCurvatureConsumer
open ProIntrinsicPotentialAlgebraConsumer

/-- Both constructed chiral fields assemble to the prescribed full heat
potential in every compatible metric frame. This is equality of operators. -/
theorem actualPotentials_full_match (j : ι) (x : M) (hx : x ∈ C.baseSet j) :
    originalChiralAlgebraBlock (-canonicalPairPotential
      (actualPositivePotential g q hm hq β) (actualNegativePotential g q hm hq β) j x) =
      (diracPotential (metricScalarAt g x) (TwoFormWedge4.coordinates
        (curvatureForm g q hm hq β x)
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)))).toEuclideanLin.toContinuousLinearMap := by
  let F := TwoFormWedge4.coordinates (curvatureForm g q hm hq β x)
    (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x))
  have hcoords : F = complexFormCoordinates (curvatureForm g q hm hq β x)
      (fun a => ((q j x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) := by
    funext p
    simp only [F, TwoFormWedge4.coordinates, complexFormCoordinates, metricCoframeBasis_apply4]
  have hpair : -canonicalPairPotential
      (actualPositivePotential g q hm hq β) (actualNegativePotential g q hm hq β) j x =
      (positiveActionMatrixCLM (diracPotential (metricScalarAt g x) F),
        negativeActionMatrixCLM (diracPotential (metricScalarAt g x) F)) := by
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro v
      change -(positiveChartCoframe C j x
        (actualPositivePotential g q hm hq β x ((positiveChartCoframe C j x).symm v))) = _
      rw [positiveAction_diracPotential]
      congr 1
      rw [actualPositivePotential_apply, map_add, map_smul, map_smul,
        LinearIsometryEquiv.apply_symm_apply]
      have h := metricTwoFormPlus_localTriv g q hm j hx (curvatureForm g q hm hq β x)
        ((positiveChartCoframe C j x).symm v)
      change positiveChartCoframe C j x
        (metricTwoFormPlus g q x (curvatureForm g q hm hq β x)
          ((positiveChartCoframe C j x).symm v)) =
        positiveTwoFormAction _ (positiveChartCoframe C j x ((positiveChartCoframe C j x).symm v)) at h
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      rw [h, hcoords]
    · apply ContinuousLinearMap.ext
      intro v
      change -(negativeChartCoframe C j x
        (actualNegativePotential g q hm hq β x ((negativeChartCoframe C j x).symm v))) = _
      rw [negativeAction_diracPotential]
      congr 1
      rw [actualNegativePotential_apply, map_add, map_smul, map_smul,
        LinearIsometryEquiv.apply_symm_apply]
      have h := metricTwoFormMinus_localTriv g q hm j hx (curvatureForm g q hm hq β x)
        ((negativeChartCoframe C j x).symm v)
      change negativeChartCoframe C j x
        (metricTwoFormMinus g q x (curvatureForm g q hm hq β x)
          ((negativeChartCoframe C j x).symm v)) =
        negativeTwoFormAction _ (negativeChartCoframe C j x ((negativeChartCoframe C j x).symm v)) at h
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      rw [h, hcoords]
  exact (congrArg originalChiralAlgebraBlock hpair).trans
    (originalChiralAlgebraBlock_diracPotential (metricScalarAt g x) F)

#check @actualPotentials_full_match
#print axioms actualPotentials_full_match

end IndexTheory.SpinCIndex.ProPublishedPotentialBlockConsumer
