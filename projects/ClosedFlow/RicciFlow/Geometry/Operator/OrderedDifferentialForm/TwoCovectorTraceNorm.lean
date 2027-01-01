/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.CotangentNorm
import RicciFlow.Geometry.Metric.TensorFiniteSum

/-! # Coefficient-one bound for the actual two-covector pair trace

This is the algebraic residual estimate for two caloric coordinates. The
covectors are arbitrary, including zero and dependent pairs.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized actual two-form residual trace is bounded by the sum
of the two actual covector square norms, with coefficient one. -/
theorem sqrt_normSq_two_covector_trace_le {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : ι → Tensor0SSpace 1 I x) :
    Real.sqrt (normSq0S g x 2 ((-2 : ℝ) • ∑ i,
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
        (orderedCotangentForm x 2 ![α i, β i]).toContinuousMultilinearMap) / 2) ≤
      ∑ i, (normSq0S g x 1 (α i) + normSq0S g x 1 (β i)) := by
  classical
  let W (i : ι) : Tensor0SSpace 2 I x :=
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
      (orderedCotangentForm x 2 ![α i, β i]).toContinuousMultilinearMap
  have hpoint (i : ι) : normSq0S g x 2 (W i) ≤
      2 * (normSq0S g x 1 (α i) * normSq0S g x 1 (β i)) := by
    simpa only [W, show (Nat.factorial 2 : ℝ) = 2 by norm_num, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] using
      normSq_orderedCotangentForm_le g x 2 ![α i, β i]
  let : InnerProductSpace.Core ℝ (Tensor0SSpace 2 I x) :=
    (tensor0SMetricData g x 2).toCore
  let : NormedAddCommGroup (Tensor0SSpace 2 I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor0SSpace 2 I x) _ _ _
      (tensor0SMetricData g x 2).toCore
  let : InnerProductSpace ℝ (Tensor0SSpace 2 I x) :=
    @InnerProductSpace.ofCore ℝ (Tensor0SSpace 2 I x) _ _ _
      (tensor0SMetricData g x 2).toCore.toCore
  have hbridge (A : Tensor0SSpace 2 I x) : ‖A‖ ^ 2 = normSq0S g x 2 A :=
    tensor0S_norm_sq_eq_normSq0S g x A
  have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm (i : ι) : Real.sqrt 2 * ‖W i‖ ≤
      normSq0S g x 1 (α i) + normSq0S g x 1 (β i) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (add_nonneg (normSq0S_nonneg _ _ _ _) (normSq0S_nonneg _ _ _ _))).mp
    rw [mul_pow, hsqrt]
    have hh := hpoint i
    rw [← hbridge] at hh
    nlinarith only [hh,
      sq_nonneg (normSq0S g x 1 (α i) - normSq0S g x 1 (β i))]
  have hleft : Real.sqrt (normSq0S g x 2 ((-2 : ℝ) • ∑ i, W i) / 2) =
      Real.sqrt 2 * ‖∑ i, W i‖ := by
    rw [← hbridge, norm_smul, Real.norm_eq_abs]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
    simp only [mul_pow, hsqrt]
    ring
  change Real.sqrt (normSq0S g x 2 ((-2 : ℝ) • ∑ i, W i) / 2) ≤ _
  rw [hleft]
  calc
    _ ≤ Real.sqrt 2 * ∑ i, ‖W i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ i, Real.sqrt 2 * ‖W i‖ := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm i)

end RicciFlow.Geometry.Operator
