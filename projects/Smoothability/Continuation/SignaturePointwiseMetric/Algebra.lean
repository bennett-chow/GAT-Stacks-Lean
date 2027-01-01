import Continuation.SignaturePointwiseMetric.Intrinsic

/-! Algebra of the original coordinate tensor metric, using its proved intrinsic equality. -/
noncomputable section
open Manifold Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff BigOperators Matrix
namespace DifferentialGeometry.TensorMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorInnerPointwise_0s_add_left
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S₁ S₂ T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x (S₁ + S₂) T =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S₁ T +
        covariantTensorInnerPointwise (I := I) (M := M) s g x S₂ T := by
  induction s with
  | zero =>
      change (S₁ + S₂) _ * T _ = S₁ _ * T _ + S₂ _ * T _
      rw [add_apply]
      ring
  | succ s ih =>
      rw [tensorInnerPointwise_0s_succ, tensorInnerPointwise_0s_succ,
          tensorInnerPointwise_0s_succ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (S₁ + S₂).curryLeft ((chartModelBasis E) i) =
            S₁.curryLeft ((chartModelBasis E) i) +
              S₂.curryLeft ((chartModelBasis E) i) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              add_apply]
      rw [hcurry, ih]
      ring

theorem tensorInnerPointwise_0s_add_right
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S T₁ T₂ : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x S (T₁ + T₂) =
      covariantTensorInnerPointwise (I := I) (M := M) s g x S T₁ +
        covariantTensorInnerPointwise (I := I) (M := M) s g x S T₂ := by
  induction s with
  | zero =>
      change S _ * (T₁ + T₂) _ = S _ * T₁ _ + S _ * T₂ _
      rw [add_apply]
      ring
  | succ s ih =>
      rw [tensorInnerPointwise_0s_succ, tensorInnerPointwise_0s_succ,
          tensorInnerPointwise_0s_succ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (T₁ + T₂).curryLeft ((chartModelBasis E) j) =
            T₁.curryLeft ((chartModelBasis E) j) +
              T₂.curryLeft ((chartModelBasis E) j) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              add_apply]
      rw [hcurry, ih]
      ring

theorem tensorInnerPointwise_0s_smul_left
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (c : ℝ) (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x (c • S) T =
      c * covariantTensorInnerPointwise (I := I) (M := M) s g x S T := by
  induction s with
  | zero =>
      change (c • S) _ * T _ = c * (S _ * T _)
      rw [smul_apply, smul_eq_mul]
      ring
  | succ s ih =>
      rw [tensorInnerPointwise_0s_succ, tensorInnerPointwise_0s_succ,
          Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (c • S).curryLeft ((chartModelBasis E) i) =
            c • S.curryLeft ((chartModelBasis E) i) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              smul_apply]
      rw [hcurry, ih]
      ring

theorem tensorInnerPointwise_0s_smul_right
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (c : ℝ) (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x S (c • T) =
      c * covariantTensorInnerPointwise (I := I) (M := M) s g x S T := by
  induction s with
  | zero =>
      change S _ * (c • T) _ = c * (S _ * T _)
      rw [smul_apply, smul_eq_mul]
      ring
  | succ s ih =>
      rw [tensorInnerPointwise_0s_succ, tensorInnerPointwise_0s_succ,
          Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcurry :
          (c • T).curryLeft ((chartModelBasis E) j) =
            c • T.curryLeft ((chartModelBasis E) j) := by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              smul_apply]
      rw [hcurry, ih]
      ring

theorem tensorInnerPointwise_0s_symm
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x S T =
      covariantTensorInnerPointwise (I := I) (M := M) s g x T S := by
  induction s with
  | zero =>
      change S _ * T _ = T _ * S _
      ring
  | succ s ih =>
      rw [tensorInnerPointwise_0s_succ, tensorInnerPointwise_0s_succ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      have hG :
          (gramMatrixAt (I := I) (M := M) g x)⁻¹ j i =
            (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j := by
        have hherm := gramMatrixAt_inv_isHermitian (I := I) (M := M) g x
        have := hherm.apply i j
        simpa [star_trivial] using this
      rw [ih, hG]

theorem tensorInnerPointwise_0s_zero_left
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x 0 T = 0 := by
  have h := tensorInnerPointwise_0s_add_left (I := I) (M := M) g x s 0 0 T
  have h₀ : (0 : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) + 0 = 0 := add_zero _
  rw [h₀] at h
  linarith

theorem tensorInnerPointwise_0s_zero_right
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) s g x S 0 = 0 := by
  rw [tensorInnerPointwise_0s_symm]
  exact tensorInnerPointwise_0s_zero_left (I := I) (M := M) g x s S

theorem tensorInnerPointwise_0s_zero_arity_nonneg
    (g : SmoothRiemannianMetric I M) (x : M)
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) :
    0 ≤ covariantTensorInnerPointwise (I := I) (M := M) 0 g x S S := by
  change 0 ≤ S (fun i => Fin.elim0 i) * S (fun i => Fin.elim0 i)
  exact mul_self_nonneg _

theorem tensorInnerPointwise_0s_zero_arity_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (x : M)
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ) :
    covariantTensorInnerPointwise (I := I) (M := M) 0 g x S S = 0 ↔ S = 0 := by
  change S (fun i => Fin.elim0 i) * S (fun i => Fin.elim0 i) = 0 ↔ S = 0
  constructor
  · intro h
    have : S (fun i => Fin.elim0 i) = 0 := by
      rcases mul_self_eq_zero.mp h with h'
      exact h'
    ext v
    have hv : v = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    rw [hv]
    exact this
  · intro h
    rw [h]
    simp

/-- Positivity for the original recursive pairing follows from its exact intrinsic equality. -/
theorem tensorInnerPointwise_0s_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S : Tensor0SModel s ℝ E) :
    0 ≤ covariantTensorInnerPointwise s g x S S := by
  rw [covariantTensorInnerPointwise_eq_inner0S_ofModel]
  exact normSq0S_nonneg g x s _

/-- Definiteness includes every degree and zero-dimensional model spaces. -/
theorem tensorInnerPointwise_0s_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (S : Tensor0SModel s ℝ E) :
    covariantTensorInnerPointwise s g x S S = 0 ↔ S = 0 := by
  rw [covariantTensorInnerPointwise_eq_inner0S_ofModel]
  change normSq0S g x s (Tensor0SSpace.ofModel S) = 0 ↔ S = 0
  rw [normSq0S_eq_zero_iff]
  constructor
  · intro h
    simpa only [Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_zero] using
      congrArg Tensor0SSpace.toModel h
  · intro h
    subst S
    exact map_zero (tensor0SSpaceContinuousLinearEquiv s x).symm

/-- Cauchy--Schwarz with the unchanged original coordinate contraction and normalization. -/
theorem tensorInnerPointwise_0s_sq_le_mul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (S T : Tensor0SModel s ℝ E) :
    (covariantTensorInnerPointwise s g x S T) ^ 2 ≤
      covariantTensorInnerPointwise s g x S S * covariantTensorInnerPointwise s g x T T := by
  simp only [covariantTensorInnerPointwise_eq_inner0S_ofModel]
  exact inner0S_sq_le_mul g x s _ _

theorem tensorInnerPointwise_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x S T =
      tensorInnerPointwise (I := I) (M := M) g r s x T S := by
  unfold tensorInnerPointwise
  exact tensorInnerPointwise_0s_symm (I := I) (M := M) g x (r + s) _ _

theorem tensorInnerPointwise_add_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S₁ S₂ T : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x (S₁ + S₂) T =
      tensorInnerPointwise (I := I) (M := M) g r s x S₁ T +
        tensorInnerPointwise (I := I) (M := M) g r s x S₂ T := by
  unfold tensorInnerPointwise
  rw [ContinuousLinearMap.map_add]
  exact tensorInnerPointwise_0s_add_left (I := I) (M := M) g x (r + s) _ _ _

theorem tensorInnerPointwise_add_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T₁ T₂ : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x S (T₁ + T₂) =
      tensorInnerPointwise (I := I) (M := M) g r s x S T₁ +
        tensorInnerPointwise (I := I) (M := M) g r s x S T₂ := by
  unfold tensorInnerPointwise
  rw [ContinuousLinearMap.map_add]
  exact tensorInnerPointwise_0s_add_right (I := I) (M := M) g x (r + s) _ _ _

theorem tensorInnerPointwise_smul_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (S T : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x (c • S) T =
      c * tensorInnerPointwise (I := I) (M := M) g r s x S T := by
  unfold tensorInnerPointwise
  rw [ContinuousLinearMap.map_smul]
  exact tensorInnerPointwise_0s_smul_left (I := I) (M := M) g x (r + s) c _ _

theorem tensorInnerPointwise_smul_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (S T : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x S (c • T) =
      c * tensorInnerPointwise (I := I) (M := M) g r s x S T := by
  unfold tensorInnerPointwise
  rw [ContinuousLinearMap.map_smul]
  exact tensorInnerPointwise_0s_smul_right (I := I) (M := M) g x (r + s) c _ _

theorem tensorInnerPointwise_zero_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x 0 T = 0 := by
  have h := tensorInnerPointwise_add_left
    (I := I) (M := M) g r s x 0 0 T
  have h₀ : (0 : TensorRSModel r s ℝ E) + 0 = 0 := add_zero _
  rw [h₀] at h
  linarith

theorem tensorInnerPointwise_zero_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x S 0 = 0 := by
  rw [tensorInnerPointwise_symm]
  exact tensorInnerPointwise_zero_left (I := I) (M := M) g r s x S

theorem tensorInnerPointwise_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S : TensorRSModel r s ℝ E) :
    0 ≤ tensorInnerPointwise (I := I) (M := M) g r s x S S := by
  unfold tensorInnerPointwise
  exact tensorInnerPointwise_0s_nonneg (I := I) (M := M) g x (r + s) _

theorem tensorInnerPointwise_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x S S = 0 ↔ S = 0 := by
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact lowerAllUpperIndices_injective (I := I) (M := M) g r s x
      (h.trans (map_zero _).symm)
  · rw [h, map_zero]

theorem tensorInnerPointwise_sq_le_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : TensorRSModel r s ℝ E) :
    (tensorInnerPointwise (I := I) (M := M) g r s x S T) ^ 2 ≤
      tensorInnerPointwise (I := I) (M := M) g r s x S S *
        tensorInnerPointwise (I := I) (M := M) g r s x T T := by
  unfold tensorInnerPointwise
  exact tensorInnerPointwise_0s_sq_le_mul (I := I) (M := M) g (r + s) x _ _

theorem abs_tensorInnerPointwise_le_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : TensorRSModel r s ℝ E) :
    |tensorInnerPointwise (I := I) (M := M) g r s x S T| ≤
      tensorPointwiseNorm (I := I) (M := M) g r s x S *
        tensorPointwiseNorm (I := I) (M := M) g r s x T := by
  unfold tensorPointwiseNorm
  have hcs := tensorInnerPointwise_sq_le_mul (I := I) (M := M) g r s x S T
  have hSS_nn :
      0 ≤ tensorInnerPointwise (I := I) (M := M) g r s x S S :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s x S
  have hTT_nn :
      0 ≤ tensorInnerPointwise (I := I) (M := M) g r s x T T :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s x T
  have h1 : |tensorInnerPointwise (I := I) (M := M) g r s x S T| ≤
      Real.sqrt (tensorInnerPointwise (I := I) (M := M) g r s x S S *
        tensorInnerPointwise (I := I) (M := M) g r s x T T) := by
    have hb_sq :
        (tensorInnerPointwise (I := I) (M := M) g r s x S T) ^ 2 ≤
          tensorInnerPointwise (I := I) (M := M) g r s x S S *
            tensorInnerPointwise (I := I) (M := M) g r s x T T := hcs
    have habs_sq :
        |tensorInnerPointwise (I := I) (M := M) g r s x S T| =
          Real.sqrt
            ((tensorInnerPointwise (I := I) (M := M) g r s x S T) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]
    rw [habs_sq]
    exact Real.sqrt_le_sqrt hb_sq
  have h2 :
      Real.sqrt (tensorInnerPointwise (I := I) (M := M) g r s x S S *
        tensorInnerPointwise (I := I) (M := M) g r s x T T) =
          Real.sqrt (tensorInnerPointwise (I := I) (M := M) g r s x S S) *
            Real.sqrt (tensorInnerPointwise (I := I) (M := M) g r s x T T) :=
    Real.sqrt_mul hSS_nn _
  rw [h2] at h1
  exact h1

end DifferentialGeometry.TensorMetric
