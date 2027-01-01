import SpinCIndex.CanonicalDeterminant.Air.ProOriginalWholeChart

/-!
# The positive integral Chern class of the original determinant line

The integral class is the zero-section pullback of the original integral Thom
class, calibrated by the standard complex orientation. Its definition does not
use a connection, an index or a characteristic number. The curvature comparison
is unsquared and uses the existing canonical coefficient map.
-/

noncomputable section
open Bundle Set Topology DifferentialGeometry
open scoped Manifold ContDiff TensorProduct
open IndexTheory.Index IndexTheory.Index.Spin4

namespace IndexTheory.SpinCIndex

section IntegralClass
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- The independently defined positive integral first Chern class of the SAME
original determinant line. This is an abbreviation of the calibrated integral
Thom/zero-section construction, so no replacement class is introduced. -/
abbrev determinantFirstChernClass : DifferentialGeometry.Topology.integralSingularCohomology 2 M :=
  SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass C

/-- Refining the original unitary cover preserves its integral Chern class. -/
theorem determinantFirstChernClass_refinement {κ : Type*}
    (R : CocycleRefinement4.CoverRefinement C κ) :
    determinantFirstChernClass R.cocycle = determinantFirstChernClass C :=
  SpinCIndexProPositiveDeterminantClass.positiveDeterminantClass_refinement C R

end IntegralClass

open DifferentialGeometry.Geometry.Riemannian
open IndexTheory.SpinCIndex.IntegralRealSmoothComparison4
open IndexTheory.DeRham
open ProSuppliedConnectionConsumer ProDeterminantClosednessConsumer

variable {H M : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The UNSQUARED canonical real/smooth image of the positive integral first
Chern class is the actual normalized curvature class of the same determinant
connection. No fundamental class, index equation or equality of squares is an
input. Integral torsion remains in the original integral class. -/
theorem determinantFirstChernClass_curvature_image :
    integralRealSmoothMap I ((1 : ℝ) ⊗ₜ[ℤ] determinantFirstChernClass C) =
      deRhamHom 2 (DifferentialForm.closedFormToDeRham 2
        ⟨suppliedFirstChernForm g q hm hq A RA,
          suppliedFirstChernForm_isClosed g q hm hq A RA⟩) :=
  SpinCIndexProOriginalWholeChart.positiveDeterminantClass_curvature_image C A g q RA hm hq

end IndexTheory.SpinCIndex
