import IndexTheory.SpinCIndex.Integral.ChernClass4
import IndexTheory.SpinCIndex.Applications.NaturalIntegralPairing4

/-! The actual determinant curvature square evaluates to the original integral
self-intersection, using the proved unsquared image and the SAME supplied
positively calibrated fundamental class. This proof is independent of the index. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry.Riemannian
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open scoped Manifold ContDiff TensorProduct

namespace IndexTheory.SpinCIndex
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I₄ M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I₄ M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I₄ (I₄).tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
    (C.baseSet i))

/-- The normalized determinant-curvature square is the self-intersection of
its independently defined positive integral Chern class. No characteristic-
number comparison is supplied as an assumption. -/
theorem determinantFirstChernSquare_integral4
    (o : ManifoldOrientation I₄ M 4)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hcal : IntegralTangentChartOrientation4.IntegralTangentChartCalibration4 o u) :
    integralTopForm g o
      (DifferentialForm.wedge (suppliedFirstChernForm g q hm hq A RA)
        (suppliedFirstChernForm g q hm hq A RA)) =
      (Donaldson.intersectionForm u (determinantFirstChernClass C)
        (determinantFirstChernClass C) : ℝ) := by
  exact NaturalIntegralPairing4.integral_wedge_eq_intersection_of_natural_images4
    g o u hcal (determinantFirstChernClass C) (determinantFirstChernClass C)
    ⟨suppliedFirstChernForm g q hm hq A RA, suppliedFirstChernForm_isClosed g q hm hq A RA⟩
    ⟨suppliedFirstChernForm g q hm hq A RA, suppliedFirstChernForm_isClosed g q hm hq A RA⟩
    (determinantFirstChernClass_curvature_image C A g q RA hm hq)
    (determinantFirstChernClass_curvature_image C A g q RA hm hq)

end IndexTheory.SpinCIndex
