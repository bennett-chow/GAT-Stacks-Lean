import Continuation.SignaturePointwiseMetric.Metric
import Continuation.SignatureTensorMetrics.TensorMetric

/-! Exact coordinate contraction of the original recursive pointwise metric. -/
noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.TensorMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sum_fin_succ_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α] (s : ℕ) (F : (Fin (s + 1) → Idx) → α) :
    (∑ u : Fin (s + 1) → Idx, F u) = ∑ i : Idx, ∑ u : Fin s → Idx, F (Fin.cons i u) := by
  classical
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Idx)).symm
    F (fun p : Idx × (Fin s → Idx) => F (Fin.cons p.1 p.2))]
  · rw [Fintype.sum_prod_type]
  · intro u
    congr 1
    exact (Fin.cons_self_tail u).symm

private theorem map_cons {α β : Type*} {s : ℕ} (f : α → β) (i : α) (u : Fin s → α) :
    (fun k : Fin (s + 1) => f ((Fin.cons i u : Fin (s + 1) → α) k)) =
      (Fin.cons (f i) (fun k => f (u k)) : Fin (s + 1) → β) := by
  funext k
  cases k using Fin.cases <;> rfl

/-- The original recursive coordinate tensor metric is the full ordered contraction
with the inverse original Gram matrix, in every covariant degree including zero. -/
theorem covariantTensorInnerPointwise_eq_sum (g : SmoothRiemannianMetric I M) (x : M)
    (s : ℕ) (S T : Tensor0SModel s ℝ E) :
    covariantTensorInnerPointwise s g x S T =
      ∑ u : Fin s → Fin (Module.finrank ℝ E), ∑ v : Fin s → Fin (Module.finrank ℝ E),
        (∏ k, (gramMatrixAt g x)⁻¹ (u k) (v k)) *
          S (fun k => chartModelBasis E (u k)) * T (fun k => chartModelBasis E (v k)) := by
  classical
  induction s with
  | zero =>
    simp only [covariantTensorInnerPointwise, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  | succ s ih =>
    rw [tensorInnerPointwise_0s_succ]
    simp_rw [ih, sum_fin_succ_fun s, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.mul_sum, ContinuousMultilinearMap.curryLeft_apply, map_cons]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    ring

end DifferentialGeometry.TensorMetric
