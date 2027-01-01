import Continuation.SignatureMetricTraceDerivative.All

/-! The actual tensor derivative of a form is alternating in its form slots. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem total_form_eq_zero_of_eq {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M n) (x : M) (X : TangentSpace I x)
    (v : Fin n → TangentSpace I x) (i j : Fin n) (hv : v i = v j) (hij : i ≠ j) :
    totalNabla0SFun n cov (AlternatingSection.toMultilinearSection α) x (Fin.cons X v) = 0 := by
  classical
  let A : Tensor0SField ∞ n (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  change totalNabla0SFun n cov A x (Fin.cons X v) = 0
  choose V hVx hVcov using fun a => TensorLieDeriv.exists_cov_zero_at cov x (v a)
  let W := Function.update V j (V i)
  have hWx (a : Fin n) : W a x = v a := by
    by_cases ha : a = j
    · subst a
      simp only [W, Function.update_self, hVx, hv]
    · simpa only [W, Function.update_of_ne ha] using hVx a
  have hWcov (a : Fin n) : cov (fun y => W a y) x = 0 := by
    by_cases ha : a = j
    · subst a
      simpa only [W, Function.update_self] using hVcov i
    · simpa only [W, Function.update_of_ne ha] using hVcov a
  have hz : (fun y => A y (fun a => W a y)) = fun _ : M => (0 : ℝ) := by
    funext y
    change α y (fun a => W a y) = 0
    apply (α y).map_eq_zero_of_eq _ (i := i) (j := j) _ hij
    simp only [W, Function.update_of_ne hij, Function.update_self]
  have he := mvfderiv_tensor0SField_eval_of_cov_zero cov A W x hWcov X
  simp only [hWx] at he
  rw [hz, mvfderiv_const] at he
  exact he.symm

/-- Normalized alternation leaves the actual form slots of the total covariant
 derivative unchanged. The leading derivative vector is fixed, in every degree. -/
theorem totalNabla0SFun_form_normalizedAlternatization {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M n) (x : M) (X : TangentSpace I x) :
    (ContinuousMultilinearMap.normalizedAlternatizationCLM
      ((totalNabla0SFun n cov
        (AlternatingSection.toMultilinearSection α) x).curryLeft X)).toContinuousMultilinearMap =
      (totalNabla0SFun n cov (AlternatingSection.toMultilinearSection α) x).curryLeft X := by
  let A : Tensor0SField ∞ n (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection α
  let F := (totalNabla0SFun n cov A x).curryLeft X
  let β : TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
    ⟨F, fun v i j h hne => total_form_eq_zero_of_eq cov α x X v i j h hne⟩
  change (ContinuousMultilinearMap.normalizedAlternatizationCLM
    β.toContinuousMultilinearMap).toContinuousMultilinearMap = β.toContinuousMultilinearMap
  rw [ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap]

end DifferentialGeometry.Tensor0SBundle
