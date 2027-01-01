import Continuation.SignatureRicciTrace.RicciPointwise
import Continuation.SignatureRicciTrace.TraceSection
import Continuation.SignatureMixedCurvature.All

/-! The original smooth Ricci section and exact pointwise trace. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x


namespace CovariantDerivative
noncomputable def ricciSection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    [T2Space M] :
    Tensor02Section (I := I) (M := M) :=
  by
    haveI : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
      simpa using (inferInstance : IsManifold I ∞ M)
    exact tensorRSFieldApplyInput (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞
      (contractTensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := ∞) 0 2 (rm13Section (I := I) (M := M) cov hcov))
      (Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞)

@[simp]
theorem ricciSection_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    [T2Space M]
    (x : M) :
    ricciSection (I := I) (M := M) cov hcov x =
      ricciCurvatureAt cov hcov x := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hone :
      Tensor0SField.one0 (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) ∞ x =
        scalarOne0S (I := I) x := by
    rfl
  simp [ricciSection, ricciCurvatureAt, ricciFromRm13At, contractTensorRSField,
    contractTensorRSFieldFun, hone]

theorem ricciSection_eq_trace
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    [T2Space M]
    (x : M) :
    ricciSection (I := I) (M := M) cov hcov x =
      ricciFromRm13At (I := I) (M := M)
        (rm13Section (I := I) (M := M) cov hcov x) := by
  rw [ricciSection_apply, rm13Section_apply, ricciCurvatureAt_eq_trace]


end CovariantDerivative
end DifferentialGeometry.Geometry.Curvature
