import Continuation.SignatureSecondOrderGreen.Current
import Continuation.SignatureRoughLaplacian.Orthonormal

/-! Orthonormal contractions of the original tensor energy and rough trace. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- Splitting the leading tensor slot gives the full ordered energy, without a factorial. -/
theorem inner0S_eq_sum_curryLeft_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A B : Tensor0SSpace (s + 1) I x) :
    inner0S g x (s + 1) A B = ∑ i, inner0S g x s
      (Bundle.continuousMultilinearMap.curryLeftEquiv (𝕜 := ℝ) (F := E)
        (E := TangentSpace I) s x A (b i))
      (Bundle.continuousMultilinearMap.curryLeftEquiv (𝕜 := ℝ) (F := E)
        (E := TangentSpace I) s x B (b i)) := by
  classical
  rw [inner0S_eq_sum_orthonormalBasis g x (s + 1) b hb]
  conv_rhs =>
    arg 2
    ext i
    erw [inner0S_eq_sum_orthonormalBasis g x s b hb]
  trans ∑ p : ι × (Fin s → ι),
    A (Fin.cons (b p.1) (fun a => b (p.2 a))) *
      B (Fin.cons (b p.1) (fun a => b (p.2 a)))
  · apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => ι)).symm
    intro v
    change A (fun a => b (v a)) * B (fun a => b (v a)) =
      A (Fin.cons (b (v 0)) (fun a => b (v a.succ))) *
        B (Fin.cons (b (v 0)) (fun a => b (v a.succ)))
    exact congrArg (fun w => A w * B w) (Fin.cons_self_tail (fun a => b (v a))).symm
  · rw [Fintype.sum_prod_type]
    rfl

/-- Pairing the original metric trace is the sum of its diagonal tensor pairings. -/
theorem inner0S_metricTraceFirstTwo_eq_sum_orthonormal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A : Tensor0SSpace (s + 2) I x) (B : Tensor0SSpace s I x) :
    inner0S g x s (metricTraceFirstTwo0STensor g A) B =
      ∑ i, inner0S g x s
        (Bundle.continuousMultilinearMap.curryLeftEquiv (𝕜 := ℝ) (F := E)
          (E := TangentSpace I) s x
          (Bundle.continuousMultilinearMap.curryLeftEquiv (𝕜 := ℝ) (F := E)
            (E := TangentSpace I) (s + 1) x A (b i)) (b i)) B := by
  classical
  rw [inner0S_eq_sum_orthonormalBasis g x s b hb]
  conv_rhs =>
    arg 2
    ext i
    erw [inner0S_eq_sum_orthonormalBasis g x s b hb]
  simp_rw [metricTraceFirstTwo0STensor_apply_orthonormal g x A b hb, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

end DifferentialGeometry.Tensor0SBundle
