/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CurvatureConnectionJet
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering

/-! Exact relowering identities for curvature-jet convergence. -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Tensor
open DifferentialGeometry.Tensor.RSTensor (metricTraceFirstTwoField)
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem exists_iter_cov_metric_trace_first_two_bound (r k : ℕ) :
    ∃ C > 0, ∀ (G : SmoothRiemannianMetric I M)
      (T : Tensor0SField (I := I) (M := M) ∞ (r + 2)) (x : M),
      Real.sqrt (normSq0S G x (r + k)
        (iterCov G r (metricTraceFirstTwoField G T) k x)) ≤
      C * Real.sqrt (normSq0S G x ((r + 2) + k)
        (iterCov G (r + 2) T k x)) := by
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ ((r + k) + 2)
  refine ⟨1 + Real.sqrt D, by positivity, ?_⟩
  intro G T x
  have h := Real.sqrt_le_sqrt (norm_sq_iter_cov_metric_trace_first_two_le G T k x)
  change _ ≤ Real.sqrt (D * normSq0S G x ((r + 2) + k)
    (iterCov G (r + 2) T k x)) at h
  rw [Real.sqrt_mul (by dsimp only [D]; positivity : 0 ≤ D)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg D])
    (Real.sqrt_nonneg _))


omit [T2Space M] in
/-- Relowering with the same actual metric fixes every covariant tensor field. -/
theorem tensor_reLower_self (g : SmoothRiemannianMetric I M) {r : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ (r + 1)) : reLower g g T = T := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext (I := I) _ x
  intro v
  change Tensor0SSpace.eval (reLower g g T x) v = Tensor0SSpace.eval (T x) v
  rw [reLower_apply,sharpFlat_self,Function.update_eq_self]

omit [T2Space M] in
private theorem product_sub_right {r s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ r)
    (A B : Tensor0SField (I := I) (M := M) ∞ s) :
    tensor0SFieldProduct ∞ T (A-B) = tensor0SFieldProduct ∞ T A - tensor0SFieldProduct ∞ T B := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext (I := I) _ x
  intro v
  change Tensor0SSpace.eval (tensor0SFieldProduct ∞ T (A-B) x) v =
    Tensor0SSpace.eval (tensor0SFieldProduct ∞ T A x) v -
      Tensor0SSpace.eval (tensor0SFieldProduct ∞ T B x) v
  simp only [Tensor0SSpace.eval_eq]
  rw [tensor0SField_product_apply,tensor0SField_product_apply,tensor0SField_product_apply]
  change _ * (Tensor0SSpace.eval (A x) _ - Tensor0SSpace.eval (B x) _) = _
  simp only [Tensor0SSpace.eval_eq]
  ring

omit [T2Space M] in
private theorem perm_sub {r r' : ℕ} (e : Fin r ≃ Fin r')
    (A B : Tensor0SField (I := I) (M := M) ∞ r) :
    Tensor0SField.domDomCongr ∞ e (A-B) =
      Tensor0SField.domDomCongr ∞ e A - Tensor0SField.domDomCongr ∞ e B := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext (I := I) _ x
  intro v
  rfl

omit [T2Space M] in
private theorem trace_sub (g : SmoothRiemannianMetric I M) {r : ℕ}
    (A B : Tensor0SField (I := I) (M := M) ∞ (r + 2)) :
    metricTraceFirstTwoField g (A-B) =
      metricTraceFirstTwoField g A - metricTraceFirstTwoField g B := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B,metricTraceFirstTwoField_add,
    metricTraceFirstTwoField_smul,neg_one_smul,sub_eq_add_neg]

omit [T2Space M] in
/-- The relowering defect is a tensor contraction containing the actual metric
difference as a factor, before taking any derivatives. -/
theorem tensor_reLower_defect_eq_metric_difference
    (g G : SmoothRiemannianMetric I M) (T : Tensor0SField (I := I) (M := M) ∞ 4) :
    reLower g G T - T = metricTraceFirstTwoField G
      (Tensor0SField.domDomCongr ∞ (reLowerPermutationWithTwoInputs 3)
        (tensor0SFieldProduct ∞ T (metricTensorField g - metricTensorField G))) := by
  rw [product_sub_right,perm_sub,trace_sub]
  change reLower g G T - T = reLower g G T - reLower G G T
  rw [tensor_reLower_self]

/-- The curvature of the actual connection, lowered with the model metric,
relowers exactly to the actual source Riemann tensor. -/
theorem metricRm04_eq_reLower_connection_curvature
    (g G : SmoothRiemannianMetric I M) :
    metricRm04 g = reLower g G
      (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext (I := I) _ x
  intro w
  have hw : w = vec4 (w 0) (w 1) (w 2) (w 3) := by
    funext i; fin_cases i <;> rfl
  have hupd : Function.update (vec4 (w 0) (w 1) (w 2) (w 3)) (Fin.last 3)
      (sharpFlat g G x ((vec4 (w 0) (w 1) (w 2) (w 3)) (Fin.last 3))) =
      vec4 (w 0) (w 1) (w 2) (sharpFlat g G x (w 3)) := by
    funext i; fin_cases i <;> simp [vec4,Function.update]
  change Tensor0SSpace.eval (metricRm04 g x) w =
    Tensor0SSpace.eval (reLower g G
      (CovariantDerivative.rm04Section G (metricCov g) (metricCov_smooth g)) x) w
  rw [hw,reLower_apply,hupd]
  change CovariantDerivative.rm04Section g (metricCov g) (metricCov_smooth g) x
      (vec4 (w 0) (w 1) (w 2) (w 3)) = _
  simp only [Tensor0SSpace.eval_eq]
  rw [CovariantDerivative.rm04Section_apply_const,CovariantDerivative.rm04Section_apply_const]
  rw [G.symm x (sharpFlat g G x (w 3)),inner_sharpFlat]
  exact g.symm x _ _

/-- Every reference derivative of the relowering defect contains a small
metric-difference jet. The bound uses the actual tensor Leibniz formula. -/
theorem exists_iterCov_reLower_defect_bound (j : ℕ) :
    ∃ C > 0, ∀ (g G : SmoothRiemannianMetric I M)
      (T : Tensor0SField (I := I) (M := M) ∞ 4) (x : M),
      Real.sqrt (normSq0S G x (4+j) (iterCov G 4 (reLower g G T - T) j x)) ≤
        C*∑ k ∈ Finset.range (j+1), (j.choose k : ℝ)*
          Real.sqrt (normSq0S G x (4+k) (iterCov G 4 T k x))*
          metricDerivNorm (j-k) g G G x := by
  obtain ⟨C,hC,htrace⟩ := exists_iter_cov_metric_trace_first_two_bound (I := I) (M := M) 4 j
  refine ⟨C,hC,?_⟩
  intro g G T x
  rw [tensor_reLower_defect_eq_metric_difference]
  have ht := htrace G (Tensor0SField.domDomCongr ∞ (reLowerPermutationWithTwoInputs 3)
    (tensor0SFieldProduct ∞ T (metricTensorField g - metricTensorField G))) x
  obtain ⟨b,hb⟩ := exists_orthonormal_basis G x
  have hi := metricInverseInBasis_identity_of_orthonormal G b hb
  rw [normSq0S_iterCov_domDomCongr G (reLowerPermutationWithTwoInputs 3)
    (tensor0SFieldProduct ∞ T (metricTensorField g - metricTensorField G)) j x b hi] at ht
  have hp := iterCov_product_sqrtNormSq_le G x b hi j T
    (metricTensorField g - metricTensorField G)
  have he (k : ℕ) : Real.sqrt (normSq0S G x (2+k)
      (iterCov G 2 (metricTensorField g - metricTensorField G) k x)) =
      metricDerivNorm k g G G x := by
    exact (metricDerivNorm_eq_iterCov g G G k b hi).symm
  simp_rw [he] at hp
  exact ht.trans (mul_le_mul_of_nonneg_left hp hC.le)

end RicciFlow.VolumeDichotomy
