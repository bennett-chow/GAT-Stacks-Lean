import Continuation.SignatureCovariantCommutator.Metric
import Continuation.SignatureAlternatingSections.Sections

/-! The original smooth two-form potential as a trace of actual covariant commutators. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The original smooth two-form curvature potential equals the orthonormal contraction
of the actual second covariant derivative commutators. -/
theorem smoothTwoFormCurvaturePotential_eq_commutator_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : ι) :
    let D := metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α))
    smoothTwoFormCurvaturePotential g α x ![b i, b j] =
      ∑ k, ((D x ![b k, b i, b k, b j] - D x ![b i, b k, b k, b j]) -
        (D x ![b k, b j, b k, b i] - D x ![b j, b k, b k, b i])) := by
  dsimp only
  rw [smoothTwoFormCurvaturePotential_apply, metricTwoFormCurvaturePotential_apply_basis g x b hON]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  · exact (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection α)
      x (b k) (b i) ![b k, b j]).symm
  · exact (metricNabla0S_commutator g (AlternatingSection.toMultilinearSection α)
      x (b k) (b j) ![b k, b i]).symm

end IndexTheory
