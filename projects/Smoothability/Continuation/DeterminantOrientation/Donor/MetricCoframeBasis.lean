import Continuation.SpinCCompatibility.Donor.MetricCoframe4
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Original actual coframe basis and its metric orthonormality. -/
noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Index
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
/-- Transport a model basis to the metric coframe basis in the tangent fiber. -/
def metricCoframeBasis {ι : Type*} (b : Module.Basis ι ℝ E)
    (g : SmoothRiemannianMetric I M) {x : M} (q : MetricTangentCoframe g x) :
    Module.Basis ι ℝ (TangentSpace I x) :=
  b.map ((q.toContinuousLinearEquiv g).symm.toLinearEquiv)

omit [FiniteDimensional ℝ E] in
theorem metricCoframeBasis_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) (i j : ι) :
    g.inner x (metricCoframeBasis b.toBasis g q i) (metricCoframeBasis b.toBasis g q j) =
      if i = j then 1 else 0 := by
  change g.inner x ((q.toContinuousLinearEquiv g).symm (b i))
    ((q.toContinuousLinearEquiv g).symm (b j)) = _
  rw [MetricTangentCoframe.inner_symm_continuousLinearEquiv]
  exact b.inner_eq_ite i j

end IndexTheory.Index
