import Continuation.SignaturePointwiseMetric.Contraction

/-! Original coordinate tensor metric invariance under actual slot permutations. -/
noncomputable section
open Manifold Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff BigOperators Matrix
namespace DifferentialGeometry.TensorMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem tensorInnerPointwise_0s_domDomCongr
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (σ : Equiv.Perm (Fin s))
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x
        (S.domDomCongr σ) (T.domDomCongr σ) =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S T := by
  classical
  set n := Module.finrank ℝ E with hn_def
  rw [covariantTensorInnerPointwise_eq_sum, covariantTensorInnerPointwise_eq_sum]
  have hterm :
      ∀ i j : Fin s → Fin n,
        (∏ a : Fin s,
            (gramMatrixAt (I := I) (M := M) g x)⁻¹ (i a) (j a)) *
          (S.domDomCongr σ) (fun a => (chartModelBasis E) (i a)) *
            (T.domDomCongr σ) (fun a => (chartModelBasis E) (j a))
          = (∏ a : Fin s,
              (gramMatrixAt (I := I) (M := M) g x)⁻¹
                ((i ∘ σ) a) ((j ∘ σ) a)) *
            S (fun a => (chartModelBasis E) ((i ∘ σ) a)) *
              T (fun a => (chartModelBasis E) ((j ∘ σ) a)) := by
    intro i j
    have hprod :
        (∏ a : Fin s,
            (gramMatrixAt (I := I) (M := M) g x)⁻¹ (i a) (j a))
          = ∏ a : Fin s,
              (gramMatrixAt (I := I) (M := M) g x)⁻¹
                ((i ∘ σ) a) ((j ∘ σ) a) := by
      symm
      exact Equiv.prod_comp σ
        (fun a => (gramMatrixAt (I := I) (M := M) g x)⁻¹ (i a) (j a))
    have hS :
        (S.domDomCongr σ) (fun a => (chartModelBasis E) (i a))
          = S (fun a => (chartModelBasis E) ((i ∘ σ) a)) := by
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      rfl
    have hT :
        (T.domDomCongr σ) (fun a => (chartModelBasis E) (j a))
          = T (fun a => (chartModelBasis E) ((j ∘ σ) a)) := by
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      rfl
    rw [hprod, hS, hT]
  rw [Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => hterm i j))]
  have hreindex :
      ∀ K : (Fin s → Fin n) → ℝ,
        ∑ i : Fin s → Fin n, K (i ∘ σ) = ∑ i : Fin s → Fin n, K i := by
    intro K
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)))
      (fun i => K (i ∘ σ)) K (fun i => by congr 1)
  rw [show (∑ i : Fin s → Fin n, ∑ j : Fin s → Fin n,
              (∏ a : Fin s,
                  (gramMatrixAt (I := I) (M := M) g x)⁻¹
                    ((i ∘ σ) a) ((j ∘ σ) a)) *
                S (fun a => (chartModelBasis E) ((i ∘ σ) a)) *
                  T (fun a => (chartModelBasis E) ((j ∘ σ) a)))
        = ∑ i : Fin s → Fin n,
            (fun i' => ∑ j : Fin s → Fin n,
                (∏ a : Fin s,
                    (gramMatrixAt (I := I) (M := M) g x)⁻¹
                      (i' a) ((j ∘ σ) a)) *
                  S (fun a => (chartModelBasis E) (i' a)) *
                    T (fun a => (chartModelBasis E) ((j ∘ σ) a)))
              (i ∘ σ) from rfl]
  rw [hreindex
        (fun i' => ∑ j : Fin s → Fin n,
            (∏ a : Fin s,
                (gramMatrixAt (I := I) (M := M) g x)⁻¹
                  (i' a) ((j ∘ σ) a)) *
              S (fun a => (chartModelBasis E) (i' a)) *
                T (fun a => (chartModelBasis E) ((j ∘ σ) a)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact hreindex
    (fun j => (∏ a : Fin s,
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ (i a) (j a)) *
      S (fun a => (chartModelBasis E) (i a)) *
        T (fun a => (chartModelBasis E) (j a)))

theorem tensorInnerPointwise_0s_domDomCongr_swap
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (a b : Fin s)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x
        (S.domDomCongr (Equiv.swap a b)) (T.domDomCongr (Equiv.swap a b)) =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S T :=
  tensorInnerPointwise_0s_domDomCongr (I := I) (M := M) g x s
    (Equiv.swap a b) S T

theorem tensorInnerPointwise_0s_domDomCongr_cycleRange
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (b : Fin s)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x
        (S.domDomCongr (Fin.cycleRange b))
        (T.domDomCongr (Fin.cycleRange b)) =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S T :=
  tensorInnerPointwise_0s_domDomCongr (I := I) (M := M) g x s
    (Fin.cycleRange b) S T

theorem tensorInnerPointwise_0s_domDomCongr_finRotate
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x
        (S.domDomCongr (finRotate s)) (T.domDomCongr (finRotate s)) =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S T :=
  tensorInnerPointwise_0s_domDomCongr (I := I) (M := M) g x s
    (finRotate s) S T

end DifferentialGeometry.TensorMetric
