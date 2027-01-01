import Continuation.SignatureInducedConnection.Alternating
import Continuation.SignatureCovariantTensor.All
import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm

/-! Exact comparison of the original induced connections with the original total derivative. -/
noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The unchanged original induced multilinear connection agrees with the total tensor
covariant derivative on smooth sections, in every rank including zero. -/
theorem totalNabla0SFun_apply_eq_multilinear
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (x : M) (X : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    totalNabla0SFun s cov A x (Fin.cons X v) =
      cov.multilinear s (fun y => A y) x X v := by
  choose V hV using fun i : Fin s => ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v i)
  have hv : (fun i => V i x) = v := funext hV
  have h₁ := totalNabla0SFun_apply_differentiable_slots s cov A (fun i y => V i y)
    (fun i => (V i).mdifferentiableAt) X
  have h₂ := CovariantDerivative.multilinear_apply cov s (fun i y => V i y)
    A.mdifferentiableAt (fun i => (V i).mdifferentiableAt) X
  rw [hv] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The total tensor covariant derivative of a smooth form agrees with the original
alternating covariant derivative, in every degree and for any connection. -/
theorem totalNabla0SFun_toMultilinearSection_apply {k : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M k) (x : M) (X : TangentSpace I x)
    (v : Fin k → TangentSpace I x) :
    totalNabla0SFun k cov (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) =
      cov.alternating k (fun y => α y) x X v := by
  let A : Tensor0SField ∞ k (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  change totalNabla0SFun k cov A x (Fin.cons X v) = _
  rw [totalNabla0SFun_apply_eq_multilinear]
  change cov.multilinear k (fun y => (α y).toContinuousMultilinearMap) x X v =
    (cov.alternating k (fun y => α y) x X).toContinuousMultilinearMap v
  rw [CovariantDerivative.alternating_toMultilinear cov k α.mdifferentiableAt X]

end DifferentialGeometry.Tensor0SBundle
