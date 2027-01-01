import IndexTheory.Analysis.OneFormHeatKernel
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Uniform bounds for the one-form heat kernel

For `t ≥ a > 0` the one-form heat kernel is bounded uniformly in `t`, `x`, `y` in the exterior
fibre norm; this gives `L¹` column bounds at times bounded away from zero.
-/

noncomputable section

namespace IndexTheory


section OneFormHeatKernelBound
open Bundle Manifold DifferentialGeometry
open Analysis DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem oneFormFiber_inner_eq_ext_bnd (x : M)
    (v w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (oneFormMetricData g x).inner v w = metricExteriorInnerAt g x v w := by
  rw [oneFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 1 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 1 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 1 : ℝ) = 1 by norm_num, one_mul] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- The adjoint of heat evaluation is bounded by the evaluation constant, uniformly for all
times `t ≥ a > 0` and all points. -/
theorem exists_oneFormHeatEvaluationAdjoint_bound_Ici (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (hat : a ≤ t) (x : M) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ),
      ‖oneFormHeatEvaluationAdjoint g o t (ha.trans_le hat) x w‖ ≤
        C * Real.sqrt (metricExteriorInnerAt g x w w) := by
  obtain ⟨C, hC, hb⟩ := exists_uniform_oneFormHeat_evaluation_bound_Ici g o a ha
  refine ⟨C, hC, fun t hat x w => ?_⟩
  set θ := oneFormHeatEvaluationAdjoint g o t (ha.trans_le hat) x w
  have hA := hb t hat θ x
  have hsq : ‖θ‖ ^ 2 = metricExteriorInnerAt g x w
      ((smoothOneFormHeatSemigroup g o t (ha.trans_le hat) θ) x) := by
    rw [← real_inner_self_eq_norm_sq, oneFormHeatEvaluationAdjoint_inner,
      oneFormFiber_inner_eq_ext_bnd, oneFormHeatEvaluation_apply]
  have hcs := metricExteriorInnerAt_sq_le g x w
    ((smoothOneFormHeatSemigroup g o t (ha.trans_le hat) θ) x)
  have hww := metricExteriorInnerAt_self_nonneg g x w
  have hle : (‖θ‖ ^ 2) ^ 2 ≤ (C * Real.sqrt (metricExteriorInnerAt g x w w) * ‖θ‖) ^ 2 := by
    rw [hsq]
    calc _ ≤ _ := hcs
      _ ≤ metricExteriorInnerAt g x w w * (C ^ 2 * ‖θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hA hww
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hww]; ring
  have hle' : ‖θ‖ ^ 2 ≤ C * Real.sqrt (metricExteriorInnerAt g x w w) * ‖θ‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hle
  rcases (norm_nonneg θ).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **Uniform pointwise bound for the one-form heat kernel.** For every `a > 0` there is one
constant with `|⟨w, K_t(x, y) v⟩| ≤ C |v| |w|` for all `t ≥ a` and all `x, y`, where `|·|` is the
exterior fibre norm. In particular `y ↦ K_t(x, y)` is uniformly bounded, which gives the `L¹`
column bound `sup_x ∫ |K_t(x, y)| dy ≤ C vol(M)` for `t ≥ a`. -/
theorem exists_oneFormHeatKernel_bound_Ici (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (hat : a ≤ t) (x y : M)
      (v : TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) (w : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ),
      |metricExteriorInnerAt g x w (oneFormHeatKernel g o t (ha.trans_le hat) x y v)| ≤
        C * Real.sqrt (metricExteriorInnerAt g y v v) *
          Real.sqrt (metricExteriorInnerAt g x w w) := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHeatEvaluationAdjoint_bound_Ici g o (a / 2) (half_pos ha)
  refine ⟨C ^ 2, sq_nonneg C, fun t hat x y v w => ?_⟩
  have h2 : a / 2 ≤ t / 2 := by linarith
  have hk := oneFormHeatKernel_inner g o t (ha.trans_le hat) x y v w
  rw [← oneFormFiber_inner_eq_ext_bnd, (oneFormMetricData g x).inner_comm, hk]
  calc _ ≤ ‖oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos (ha.trans_le hat)) y v‖ *
        ‖oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos (ha.trans_le hat)) x w‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (C * Real.sqrt (metricExteriorInnerAt g y v v)) *
        (C * Real.sqrt (metricExteriorInnerAt g x w w)) :=
      mul_le_mul (hb (t / 2) h2 y v) (hb (t / 2) h2 x w) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OneFormHeatKernelBound

end IndexTheory
