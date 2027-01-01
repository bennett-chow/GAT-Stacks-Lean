import Continuation.SignatureCurvatureAction.CurvatureAction
import Continuation.SignatureScalarCurvature.CurvatureTensor

/-! The original covariant curvature action is the actual connection curvature slot action. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The original curvature action of the original mixed tensor is the negative
sum of the same connection's curvature in every covariant slot, also in rank zero. -/
theorem curvatureAction0SAt_rm13Section
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    {x : M} {s : ℕ} (A : Tensor0SSpace s I x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    letI : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
      ⟨hcov isOpen_univ⟩
    curvatureAction0SAt (CovariantDerivative.rm13Section cov hcov) A X Y slots =
      -∑ q, A (Function.update slots q (cov.curvatureTensor x X Y (slots q))) := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  unfold curvatureAction0SAt
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [CovariantDerivative.rm13Section_apply,
    CovariantDerivative.riemannCurvatureAt_apply_curvatureTensor, cotangentToDual_apply,
    oneFormAtSlot0S_apply]

end DifferentialGeometry.Tensor.RSTensor
