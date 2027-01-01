import Continuation.SignatureMetricTraceDerivative.OneJet

/-! Actual tensor evaluation along smooth sections with zero covariant first jet. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

theorem contMDiff_tensor0SField_eval {s : ℕ}
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (V : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => A y (fun i => V i y)) := by
  intro y
  exact contMDiffAt_section_apply A (A.contMDiff y) (fun i => V i)
    (fun i => (V i).contMDiff y)

theorem mvfderiv_tensor0SField_eval_of_cov_zero {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (V : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (hcov : ∀ i, cov (fun y => V i y) x = 0) (X : TangentSpace I x) :
    mvfderiv I (fun y => A y (fun i => V i y)) x X =
      totalNabla0SFun s cov A x (Fin.cons X (fun i => V i x)) := by
  rw [totalNabla0SFun_apply_differentiable_slots s cov A (fun i => V i)
    (fun i => (V i).mdifferentiableAt)]
  have hz (i : Fin s) : A x (Function.update (fun j => V j x) i
      (cov (fun y => V i y) x X)) = 0 := by
    rw [hcov]
    exact (A x).map_coord_zero i (Function.update_self ..)
  simp only [hz, Finset.sum_const_zero, sub_zero]

end DifferentialGeometry.Tensor.RSTensor
