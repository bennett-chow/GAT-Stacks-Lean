import Continuation.SignatureMetricTraceDerivative.All

/-! Product and slot-permutation rules for the original total covariant derivative. -/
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

/-- The original total covariant derivative obeys the tensor-product rule in all ranks,
without a smoothness hypothesis on the connection. -/
theorem totalNabla0SFun_product_apply {s q : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField ∞ s (I := I) (M := M))
    (B : Tensor0SField ∞ q (I := I) (M := M))
    (x : M) (X : TangentSpace I x) (v : Fin (s + q) → TangentSpace I x) :
    totalNabla0SFun (s + q) cov (tensor0SFieldProduct ∞ A B) x (Fin.cons X v) =
      totalNabla0SFun s cov A x (Fin.cons X (v ∘ Fin.castAdd q)) *
        B x (v ∘ Fin.natAdd s) +
      A x (v ∘ Fin.castAdd q) *
        totalNabla0SFun q cov B x (Fin.cons X (v ∘ Fin.natAdd s)) := by
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at cov x (v i)
  let VA := fun i : Fin s => V (Fin.castAdd q i)
  let VB := fun i : Fin q => V (Fin.natAdd s i)
  let fA := fun y => A y (fun i => VA i y)
  let fB := fun y => B y (fun i => VB i y)
  have hfA : MDifferentiableAt I 𝓘(ℝ) fA x :=
    (contMDiff_tensor0SField_eval A VA).mdifferentiableAt (by simp)
  have hfB : MDifferentiableAt I 𝓘(ℝ) fB x :=
    (contMDiff_tensor0SField_eval B VB).mdifferentiableAt (by simp)
  have hP := mvfderiv_tensor0SField_eval_of_cov_zero cov
    (tensor0SFieldProduct ∞ A B) V x hVcov X
  have hfun : (fun y => tensor0SFieldProduct ∞ A B y (fun i => V i y)) =
      fun y => fA y * fB y := by
    funext y
    exact Bundle.continuousMultilinearMap.product_fun_apply (A y) (B y) (fun i => V i y)
  rw [hfun, mvfderiv_fun_mul hfA hfB] at hP
  change fA x * mvfderiv I fB x X + fB x * mvfderiv I fA x X = _ at hP
  have hA := mvfderiv_tensor0SField_eval_of_cov_zero cov A VA x
    (fun i => hVcov (Fin.castAdd q i)) X
  have hB := mvfderiv_tensor0SField_eval_of_cov_zero cov B VB x
    (fun i => hVcov (Fin.natAdd s i)) X
  rw [hA, hB] at hP
  simp only [fA, fB, VA, VB, hVx] at hP
  exact hP.symm.trans (by simp only [Function.comp_def]; ring)

/-- Reindexing tensor slots reindexes only those slots of the actual total derivative;
the leading derivative slot is fixed. -/
theorem totalNabla0SFun_domDomCongr_apply {s t : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (e : Fin s ≃ Fin t) (A : Tensor0SField ∞ s (I := I) (M := M))
    (x : M) (X : TangentSpace I x) (v : Fin t → TangentSpace I x) :
    totalNabla0SFun t cov (Tensor0SField.domDomCongr ∞ e A) x (Fin.cons X v) =
      totalNabla0SFun s cov A x (Fin.cons X (v ∘ e)) := by
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at cov x (v i)
  have hP := mvfderiv_tensor0SField_eval_of_cov_zero cov
    (Tensor0SField.domDomCongr ∞ e A) V x hVcov X
  have hA := mvfderiv_tensor0SField_eval_of_cov_zero cov A (fun i => V (e i)) x
    (fun i => hVcov (e i)) X
  have hfun : (fun y => Tensor0SField.domDomCongr ∞ e A y (fun i => V i y)) =
      fun y => A y (fun i => V (e i) y) := by
    funext y
    rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  rw [hfun, hA] at hP
  simpa only [hVx, Function.comp_def] using hP.symm

end DifferentialGeometry.Tensor0SBundle
