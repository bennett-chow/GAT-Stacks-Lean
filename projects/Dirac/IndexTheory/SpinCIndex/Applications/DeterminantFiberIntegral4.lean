import IndexTheory.SpinCIndex.Applications.DeterminantFiberModel4
import IndexTheory.SpinCIndex.Applications.ComplexCutoffIntegral

/-! Positive integral one for the actual smooth cutoff curvature form restricted to every original determinant fiber. The complex orientation is fixed by (1,i); no orientation of the base or supplied fundamental class is used. This is not the integral Chern-class comparison. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantFiberIntegral4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantCurvatureSupport4 DeterminantFiberModel4 ComplexCutoffIntegral
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The coefficient integral of the actual pullback to each original fiber is positive one. -/
theorem fiberCurvatureForm_coefficient_integral (x : M) :
    (∫ z : ℂ, fiberCurvatureForm A g q RA hm hq x z ![(1 : ℂ), Complex.I]) = 1 := by
  rw [fiberCurvatureForm_eq_model]
  exact curvatureForm_coefficient_integral

/-- Positive Thom fiber normalization as an actual manifold integral on the
literal original fiber, with its standard complex orientation. The integral
cohomology-class comparison remains a separate obligation. -/
theorem fiberCurvatureForm_integral (x : M) :
    IndexTheory.integralTopForm euclideanMetric
      (ManifoldOrientation.modelSpace Complex.orthonormalBasisOneI.toBasis.orientation
        (by simp))
      (fiberCurvatureForm A g q RA hm hq x) = 1 := by
  rw [fiberCurvatureForm_eq_model]
  exact curvatureForm_integral

end IndexTheory.SpinCIndex.DeterminantFiberIntegral4
