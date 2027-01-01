import Continuation.SpinCCompatibility.Donor.NativeConnection4
import Continuation.SpinCCompatibility.Donor.MetricCoframe4

/-! # Exact donor native chiral Dirac definitions

The actual cocycle bundles, complete geometric connection data, metric and
coframes are retained. Only the selected-chart contraction interface is needed
for the first native compatibility theorem.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Exact compatibility of the genuine spin-c cocycle with actual coframes
orthonormal for the supplied Riemannian metric. -/
def MatchesMetricCoframes : Prop :=
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  C.MatchesCoframes q

/-- Global positive chiral Dirac contraction on the actual section carrier.
The coframe is selected only to write the finite contraction. -/
def bundleDiracPlus (s : ∀ x, C.positiveCore.Fiber x) (x : M) : C.negativeCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  ∑ a : Fin 4, C.bundleCliffordPlus q x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1))
    (A.positiveCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

/-- The opposite chiral Dirac contraction uses the same metric, coframes,
cocycle, and connection data. -/
def bundleDiracMinus (s : ∀ x, C.negativeCore.Fiber x) (x : M) : C.positiveCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  ∑ a : Fin 4, C.bundleCliffordMinus q x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1))
    (A.negativeCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

/-- The selected actual coframe gives the standard finite chiral contraction. -/
theorem bundleDiracPlus_selectedFormula (s : ∀ x, C.positiveCore.Fiber x) (x : M) :
    bundleDiracPlus A g q s x = ∑ a : Fin 4,
      chiralSymbolPlus (EuclideanSpace.single a 1)
        (A.positiveCovariantDerivative s x
          (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  simp only [bundleDiracPlus, SpinCCocycle4.bundleCliffordPlus,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The selected actual coframe gives the standard finite chiral contraction. -/
theorem bundleDiracMinus_selectedFormula (s : ∀ x, C.negativeCore.Fiber x) (x : M) :
    bundleDiracMinus A g q s x = ∑ a : Fin 4,
      chiralSymbolMinus (EuclideanSpace.single a 1)
        (A.negativeCovariantDerivative s x
          (((q (C.indexAt x) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) := by
  simp only [bundleDiracMinus, SpinCCocycle4.bundleCliffordMinus,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

end Manifold
end
end IndexTheory.Index.Spin4
