import Continuation.DeterminantCurvature.Donor.ActualFirstChernForm
import Continuation.DeterminantCurvature.Donor.SuppliedCurvatureComparison

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open ProPublishedChernFormConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

variable [I.Boundaryless]

/-- The normalized smooth real curvature form of the supplied original connection.
Its evaluation on the actual intrinsic Riemann operator is proved below. -/
def suppliedFirstChernForm : DifferentialForm I M 2 :=
  actualFirstChernForm g q hm hq (suppliedPerturbation g q hm hq A RA)

/-- Literal normalization of the supplied connection's own intrinsic curvature. -/
theorem suppliedFirstChernForm_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedFirstChernForm g q hm hq A RA x v =
      -(1 / (2 * Real.pi)) * (suppliedCurvatureValue g q A RA x (v 0) (v 1)).im := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  rfl

include hm hq in
/-- The actual curvature of the supplied unitary determinant connection is imaginary. -/
theorem suppliedCurvatureValue_imaginary (x : M) (X Y : TangentSpace I x) :
    star (suppliedCurvatureValue g q A RA x X Y) = -suppliedCurvatureValue g q A RA x X Y := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  exact actualDeterminantCurvature_imaginary g q hm hq
    (suppliedPerturbation g q hm hq A RA) x ![X,Y]

/-- Unsquared Chern--Weil sign and factor for the supplied connection itself. -/
theorem suppliedFirstChernForm_normalization (x : M) (v : Fin 2 → TangentSpace I x) :
    suppliedCurvatureValue g q A RA x (v 0) (v 1) =
      -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        (suppliedFirstChernForm g q hm hq A RA x v : ℂ) := by
  rw [suppliedCurvatureValue_eq_constructed g q hm hq A RA]
  exact actualFirstChernForm_normalization g q hm hq (suppliedPerturbation g q hm hq A RA) x v

end IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
end
