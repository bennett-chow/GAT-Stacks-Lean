import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm

/-! Original pointwise section evaluation laws, using the pinned native section instances. -/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {k : ℕ}

theorem zero_apply (x : M) : (0 : DifferentialForm IM M k) x = 0 := rfl

theorem add_apply (α β : DifferentialForm IM M k) (x : M) : (α + β) x = α x + β x := rfl

theorem smul_apply (c : ℝ) (α : DifferentialForm IM M k) (x : M) :
    (c • α) x = c • α x := rfl

end DifferentialGeometry.DifferentialForm
