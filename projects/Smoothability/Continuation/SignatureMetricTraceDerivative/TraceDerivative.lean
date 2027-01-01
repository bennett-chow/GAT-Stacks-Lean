import Continuation.SignatureMetricTraceDerivative.TracePairDerivative

/-! Covariant differentiation commutes with the unchanged original metric trace. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem derivative_freeze {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : Tensor0SField ∞ (s + 2) (I := I) (M := M))
    (Y : Fin s → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (hY : ∀ a, cov (fun y => Y a y) x = 0)
    (X U V : TangentSpace I x) :
    totalNabla0SFun 2 cov (freezeTailField A Y) x (Fin.cons X (vec2 U V)) =
      totalNabla0SFun (s + 2) cov A x
        (Fin.cons X (metricTraceInput U V (fun a => Y a x))) := by
  obtain ⟨U', hUx, hUcov⟩ := TensorLieDeriv.exists_cov_zero_at cov x U
  obtain ⟨V', hVx, hVcov⟩ := TensorLieDeriv.exists_cov_zero_at cov x V
  let W : Fin 2 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    Fin.cons U' (Fin.cons V' Fin.elim0)
  let Z : Fin (s + 2) → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    Fin.cons U' (Fin.cons V' Y)
  have hW (y : M) : (fun a => W a y) = vec2 (U' y) (V' y) := by
    funext a
    fin_cases a <;> rfl
  have hZ (y : M) : (fun a => Z a y) = metricTraceInput (U' y) (V' y) (fun a => Y a y) := by
    funext a
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) a
  have hWcov (a : Fin 2) : cov (fun y => W a y) x = 0 := by
    fin_cases a
    · exact hUcov
    · exact hVcov
  have hZcov (a : Fin (s + 2)) : cov (fun y => Z a y) x = 0 := by
    exact Fin.cases hUcov (Fin.cases hVcov hY) a
  have hB := mvfderiv_tensor0SField_eval_of_cov_zero cov (freezeTailField A Y) W x hWcov X
  have hA := mvfderiv_tensor0SField_eval_of_cov_zero cov A Z x hZcov X
  have hf : (fun y => freezeTailField A Y y (fun a => W a y)) =
      (fun y => A y (fun a => Z a y)) := by
    funext y
    rw [hW, hZ, freezeTailField_apply, freezeFirstTwo0S_apply]
  rw [hf] at hB
  rw [hW, hUx, hVx] at hB
  rw [hZ, hUx, hVx] at hA
  exact hB.symm.trans hA

/-- A metric-compatible connection commutes with the original metric trace in every
covariant tensor degree, expressed in any basis with its inverse metric. -/
theorem nabla_metricTraceFirstTwo0S {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : Geometry.Connection.IsMetricCompatible cov g)
    (A : Tensor0SField ∞ (s + 2) (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b gInv)
    (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    totalNabla0SFun s cov (metricTraceFirstTwoField g A) x (Fin.cons X tail) =
      ∑ i, ∑ j, gInv i j * totalNabla0SFun (s + 2) cov A x
        (Fin.cons X (metricTraceInput (b i) (b j) tail)) := by
  choose Y hYx hYcov using fun a => TensorLieDeriv.exists_cov_zero_at cov x (tail a)
  let B := freezeTailField A Y
  have ht := mvfderiv_tensor0SField_eval_of_cov_zero cov (metricTraceFirstTwoField g A)
    Y x hYcov X
  have hf : (fun y => metricTraceFirstTwoField g A y (fun a => Y a y)) =
      (fun y => metricTracePair0SAt g (B y)) := by
    funext y
    rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply]
    rfl
  rw [hf] at ht
  simp only [hYx] at ht
  rw [← ht, mvfderiv_metricTracePair0SAt cov g hmc B x b gInv hinv X]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [hYx] using derivative_freeze cov A Y x hYcov X (b i) (b j)

/-- The original trace-derivative identity in an arbitrary orthonormal basis. -/
theorem nabla_metricTraceFirstTwo0S_orthonormal {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : Geometry.Connection.IsMetricCompatible cov g) (x : M)
    (A : Tensor0SField ∞ (s + 2) (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (X : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    totalNabla0SFun s cov (metricTraceFirstTwoField g A) x (Fin.cons X tail) =
      ∑ i, totalNabla0SFun (s + 2) cov A x
        (Fin.cons X (Fin.cons (b i) (Fin.cons (b i) tail))) := by
  have hinv : MetricInverseInBasis g x b (fun i j => if i = j then 1 else 0) := by
    intro i j
    constructor <;> simp [hb]
  rw [nabla_metricTraceFirstTwo0S cov g hmc A b _ hinv]
  simp only [ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

end DifferentialGeometry.Tensor.RSTensor
