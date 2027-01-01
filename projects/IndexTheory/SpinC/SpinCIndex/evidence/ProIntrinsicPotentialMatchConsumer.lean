import SpinCIndex.evidence.ProIntrinsicPotentialAlgebraConsumer
import SpinCIndex.evidence.ProLocalPotentialMatchConsumer

/-! A full original block match determines the intrinsic potentials on the
same dependent fibers. No index, trace identity or smooth square is assumed. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProLocalPotentialMatchConsumer
open IndexTheory.SpinCIndex.ProIntrinsicPotentialAlgebraConsumer
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.ProIntrinsicPotentialMatchConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The full negative-heat-potential block equality yields both positive
Lichnerowicz potentials, with no change of original fibers or scalar field. -/
theorem originalIntrinsicPotentials_of_full_match
    (Kp : ∀ x, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Kn : ∀ x, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (F : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (hKmatch : ∀ j, ∀ x ∈ C.baseSet j,
      originalChiralAlgebraBlock (-canonicalPairPotential Kp Kn j x) =
        (diracPotential (metricScalarAt g x) (TwoFormWedge4.coordinates (F x)
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q j x)))).toEuclideanLin.toContinuousLinearMap) :
    (∀ x v, Kp x v = ((metricScalarAt g x : ℂ) / 4) • v +
      (1 / 2 : ℂ) • metricTwoFormPlus g q x (F x) v) ∧
    (∀ x v, Kn x v = ((metricScalarAt g x : ℂ) / 4) • v +
      (1 / 2 : ℂ) • metricTwoFormMinus g q x (F x) v) := by
  have hcoords (x : M) :
      TwoFormWedge4.coordinates (F x)
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q (C.indexAt x) x)) =
      complexFormCoordinates (F x)
        (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single a 1)) := by
    funext p
    simp only [TwoFormWedge4.coordinates, complexFormCoordinates, metricCoframeBasis_apply4]
  constructor
  · intro x v
    have h := (originalPairPotential_of_full_match _ _ _
      (hKmatch (C.indexAt x) x (C.mem_baseSet_at x))).1 v
    have hc (w : C.positiveCore.Fiber x) : positiveChartCoframe C (C.indexAt x) x w = w := by
      rw [positiveChartCoframe_apply]
      exact C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) w
    have hi (w : C.positiveCore.Fiber x) : (positiveChartCoframe C (C.indexAt x) x).symm w = w := by
      rw [← hc ((positiveChartCoframe C (C.indexAt x) x).symm w)]
      exact (positiveChartCoframe C (C.indexAt x) x).apply_symm_apply w
    change positiveChartCoframe C (C.indexAt x) x
      (Kp x ((positiveChartCoframe C (C.indexAt x) x).symm v)) = _ at h
    rw [hc, hi, hcoords] at h
    exact h
  · intro x v
    have h := (originalPairPotential_of_full_match _ _ _
      (hKmatch (C.indexAt x) x (C.mem_baseSet_at x))).2 v
    have hc (w : C.negativeCore.Fiber x) : negativeChartCoframe C (C.indexAt x) x w = w := by
      rw [negativeChartCoframe_apply]
      exact C.negativeCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) w
    have hi (w : C.negativeCore.Fiber x) : (negativeChartCoframe C (C.indexAt x) x).symm w = w := by
      rw [← hc ((negativeChartCoframe C (C.indexAt x) x).symm w)]
      exact (negativeChartCoframe C (C.indexAt x) x).apply_symm_apply w
    change negativeChartCoframe C (C.indexAt x) x
      (Kn x ((negativeChartCoframe C (C.indexAt x) x).symm v)) = _ at h
    rw [hc, hi, hcoords] at h
    exact h

#check @originalIntrinsicPotentials_of_full_match
#print axioms originalIntrinsicPotentials_of_full_match

end IndexTheory.SpinCIndex.ProIntrinsicPotentialMatchConsumer
