import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The total tensor covariant derivative of a smooth form agrees with the
alternating covariant derivative, in every degree and for any connection. -/
theorem totalNabla0SFun_toMultilinearSection_apply {k : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M k) (x : M) (X : TangentSpace I x)
    (v : Fin k → TangentSpace I x) :
    totalNabla0SFun k cov
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x (Fin.cons X v) =
      cov.alternating k (fun y => α y) x X v := by
  erw [totalNabla0SFun_apply_eq_multilinear]
  change cov.multilinear k (fun y => (α y).toContinuousMultilinearMap) x X v =
    (cov.alternating k (fun y => α y) x X).toContinuousMultilinearMap v
  rw [CovariantDerivative.alternating_toMultilinear cov k α.mdifferentiableAt X]

end DifferentialGeometry.Tensor0SBundle
