import Continuation.SignatureScalarCurvature.CurvatureTensor
import Continuation.SignatureRicciTrace.BasisTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-! The original Ricci contraction is the trace of the same curvature tensor. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature.CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem ricciCurvatureAt_apply_ricciTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (Y Z : TangentSpace I x) :
    let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
      ⟨hcov isOpen_univ⟩
    ricciCurvatureAt cov hcov x (vec2 Y Z) = cov.ricciTensor x Y Z := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  dsimp only
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [ricciCurvatureAt_eq_trace, ricciFromRm13At_apply_basis_trace b,
    cov.ricciTensor_eq_sum x b]
  apply Finset.sum_congr rfl
  intro a _
  rw [riemannCurvatureAt_apply_curvatureTensor,
    cotangentToDual_dualToCotangent]
  rfl

end DifferentialGeometry.Geometry.Curvature.CovariantDerivative
