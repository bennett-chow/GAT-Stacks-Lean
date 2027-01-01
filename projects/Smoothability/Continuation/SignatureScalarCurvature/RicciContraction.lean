import Continuation.SignatureScalarCurvature.MetricRicciComparison

/-! Orthonormal contraction of the original lowered metric curvature. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem metricRicciAt_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (U V : TangentSpace I x) :
    metricRicciAt g x (vec2 U V) = ∑ i, metricRm04At g x (vec4 (b i) U V (b i)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let bON := b.toOrthonormalBasis (orthonormal_iff_ite.mpr hb)
  rw [metricRicciAt_eq_ricciTensor,
    _root_.CovariantDerivative.ricciTensor_eq_sum_inner _ x bON]
  simp only [bON, Module.Basis.coe_toOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [metricRm04At, CovariantDerivative.riemannCurvature04At_apply_curvatureTensor]
  change g.inner x (b i) _ =
    g.inner x (b i) ((Connection.LeviCivita g).curvatureTensor x (b i) U V)
  rw [Connection.LeviCivita_curvatureTensor_eq]

end DifferentialGeometry.Geometry.Curvature
