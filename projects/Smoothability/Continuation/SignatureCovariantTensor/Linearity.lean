import Continuation.SignatureCovariantTensor.TotalEvaluation
import Continuation.SignatureMixedCurvature.Evaluation

/-! Linearity of the original total covariant tensor derivative. -/

noncomputable section
open Bundle Set DifferentialGeometry.TensorLieDeriv DifferentialGeometry.TensorMultilinear
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem eval_chart_differentiable {s : ℕ}
    (α : Tensor0SField ∞ s (I := I) (M := M)) (x : M) (slots : Fin s → E) :
    MDifferentiableAt I 𝓘(𝕜, 𝕜)
      (fun p => α p (fun a => tangentConstInChart x (slots a) p)) x := by
  let : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have ht (a : Fin s) : ContMDiffAt I I.tangent 1
      (T% (tangentConstInChart x (slots a))) x :=
    (tangentConstInChart_contMDiffOn_baseSet (I := I) 1 x (slots a)).contMDiffAt
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x))
  exact (contMDiffAt_section_apply (fun p => α p)
    ((α.contMDiff x).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    (fun a => tangentConstInChart x (slots a)) ht).mdifferentiableAt (by simp)

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I 2 M] in
private theorem const_center (x : M) (v : E) : tangentConstInChart (I := I) x v x = v := by
  rw [tangentConstInChart_apply, TangentBundle.symmL_trivializationAt_eq_core
    (mem_chart_source H x)]
  change tangentCoordChange I x x x v = v
  rw [tangentCoordChange_self (mem_extChartAt_source x)]

/-- Additivity of the original total tensor derivative, without requiring a smooth connection. -/
theorem totalNabla0SFun_add {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α β : Tensor0SField ∞ s (I := I) (M := M)) (x : M) :
    totalNabla0SFun s cov (α + β) x = totalNabla0SFun s cov α x + totalNabla0SFun s cov β x := by
  ext w
  let V : Fin s → (p : M) → TangentSpace I p :=
    fun a => tangentConstInChart x (w a.succ)
  have hV (a : Fin s) : MDifferentiableAt I I.tangent (T% (V a)) x :=
    mdifferentiableAt_tangentConstInChart_of_mem (I := I) (w a.succ)
      (FiberBundle.mem_baseSet_trivializationAt' x)
  have hw : w = Fin.cons (w 0) (fun a => V a x) := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · rfl
    · exact (const_center (I := I) x (w i.succ)).symm
  rw [Tensor0SSpace.add_apply, hw]
  simp only [totalNabla0SFun_apply_differentiable_slots s cov _ V hV]
  have hf : (fun p => (α + β) p (fun a => V a p)) =
      (fun p => α p (fun a => V a p)) + (fun p => β p (fun a => V a p)) := rfl
  rw [hf, mvfderiv_add (eval_chart_differentiable α x (fun a => w a.succ))
    (eval_chart_differentiable β x (fun a => w a.succ))]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    _root_.add_apply, Finset.sum_add_distrib]
  dsimp only [V]
  abel

/-- Scalar linearity of the original total tensor derivative. -/
theorem totalNabla0SFun_smul {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (c : 𝕜)
    (α : Tensor0SField ∞ s (I := I) (M := M)) (x : M) :
    totalNabla0SFun s cov (c • α) x = c • totalNabla0SFun s cov α x := by
  ext w
  let V : Fin s → (p : M) → TangentSpace I p :=
    fun a => tangentConstInChart x (w a.succ)
  have hV (a : Fin s) : MDifferentiableAt I I.tangent (T% (V a)) x :=
    mdifferentiableAt_tangentConstInChart_of_mem (I := I) (w a.succ)
      (FiberBundle.mem_baseSet_trivializationAt' x)
  have hw : w = Fin.cons (w 0) (fun a => V a x) := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · rfl
    · exact (const_center (I := I) x (w i.succ)).symm
  rw [Tensor0SSpace.smul_apply, hw]
  simp only [totalNabla0SFun_apply_differentiable_slots s cov _ V hV]
  have hf : (fun p => (c • α) p (fun a => V a p)) =
      (fun _ : M => c) • (fun p => α p (fun a => V a p)) := rfl
  rw [hf, mvfderiv_smul mdifferentiableAt_const
    (eval_chart_differentiable α x (fun a => w a.succ))]
  simp only [mvfderiv_const, ContMDiffSection.coe_smul, Pi.smul_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, _root_.zero_apply,
    _root_.add_apply, smul_eq_mul, ← Finset.mul_sum]
  dsimp only [V]
  ring

end DifferentialGeometry.Tensor0SBundle
