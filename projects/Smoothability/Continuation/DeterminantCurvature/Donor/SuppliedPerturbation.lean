import Continuation.DeterminantCurvature.Donor.DeterminantDifference
import Continuation.DeterminantCurvature.Donor.DeterminantConnectionEquality
import Continuation.DeterminantCurvature.Donor.PerturbedGeometricForms

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
open ProUnitaryDifferenceConsumer ProConnectionEqualityConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

/-- The actual smooth difference between the supplied and reference determinant connections. -/
def suppliedPerturbation : SmoothRealOneForm (I := I) (M := M) :=
  realDeterminantDifference g q A (BundleDiracComposition4.geometricForms g q hm hq)
    RA (BundleDiracComposition4.geometricForms_regularity g q hm hq)

/-- The supplied determinant coefficients are reproduced on every active chart. -/
theorem suppliedDeterminantForm_eq (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    A.determinantForm i x =
      (perturbedGeometricForms g q hm hq
        (suppliedPerturbation g q hm hq A RA)).determinantForm i x :=
  determinant_eq_reference_add_smoothImaginary g q A
    (BundleDiracComposition4.geometricForms g q hm hq) RA
    (BundleDiracComposition4.geometricForms_regularity g q hm hq) i x hx

/-- This is equality of the original line covariant operators, not only their curvatures. -/
theorem suppliedDeterminantCovariantDerivative_eq :
    A.determinantCovariantDerivative =
      (perturbedGeometricForms g q hm hq
        (suppliedPerturbation g q hm hq A RA)).determinantCovariantDerivative :=
  determinantCovariantDerivative_eq_of_coefficients A _ (suppliedDeterminantForm_eq g q hm hq A RA)

end IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
end
