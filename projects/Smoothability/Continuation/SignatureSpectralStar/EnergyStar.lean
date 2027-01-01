import Continuation.SignatureSpectralStar.L2Star
import Continuation.SignatureHodgeCore.SmoothHodge
import Mathlib.Analysis.Normed.Operator.Extend

/-! The geometric Hodge star acts continuously on the original alternating energy completion. -/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private abbrev energyForm :=
  shiftedPotentialForm (alternatingTensorInclusion g 2) (alternatingL2TwoFormCurvaturePotential g)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)

private theorem energyForm_smooth (α β : DifferentialForm I M 2) :
    energyForm g (smoothFormToAlternatingH1 g 2 α) (smoothFormToAlternatingH1 g 2 β) =
      ⟪smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α),
        smoothFormToAlternatingL2 g 2 β⟫ + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) *
        ⟪smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2 g 2 β⟫ := by
  have h := metricHodgeLaplacianTwoForm_weak g o α (smoothFormToAlternatingH1 g 2 β)
  rw [alternatingTensorInclusion_smoothFormToAlternatingH1, inner_add_left] at h
  rw [energyForm, shiftedPotentialForm_apply, add_sub_cancel_right,
    alternatingTensorInclusion_smoothFormToAlternatingH1,
    alternatingTensorInclusion_smoothFormToAlternatingH1, h]
  ring

private theorem energyForm_smooth_star (α β : DifferentialForm I M 2) :
    energyForm g (smoothFormToAlternatingH1 g 2 (metricHodgeStarTwoForm g o α))
        (smoothFormToAlternatingH1 g 2 (metricHodgeStarTwoForm g o β)) =
      energyForm g (smoothFormToAlternatingH1 g 2 α) (smoothFormToAlternatingH1 g 2 β) := by
  rw [energyForm_smooth g o, energyForm_smooth g o, metricHodgeLaplacianTwoForm_hodgeStar]
  simp only [← metricHodgeStarTwoFormL2_smoothForm, LinearIsometryEquiv.inner_map_map]

private theorem bound_of_quadratic {D V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q : V →L[ℝ] V →L[ℝ] ℝ) (j k : D → V)
    (hco : ∀ x, ‖k x‖ ^ 2 ≤ Q (k x) (k x)) (he : ∀ x, Q (k x) (k x) = Q (j x) (j x)) :
    ∃ C : ℝ, ∀ x, ‖k x‖ ≤ C * ‖j x‖ := by
  refine ⟨Real.sqrt ‖Q‖, fun x => ?_⟩
  have h₃ : Q (j x) (j x) ≤ ‖Q‖ * ‖j x‖ * ‖j x‖ :=
    (le_abs_self _).trans (Q.le_opNorm₂ (j x) (j x))
  have hsq : ‖k x‖ ^ 2 ≤ (Real.sqrt ‖Q‖ * ‖j x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (norm_nonneg Q), sq ‖j x‖, ← mul_assoc]
    exact (hco x).trans ((he x).le.trans h₃)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

private theorem starH1_bound :
    ∃ C : ℝ, ∀ α : DifferentialForm I M 2,
      ‖smoothFormToAlternatingH1 g 2 (metricHodgeStarTwoForm g o α)‖ ≤
        C * ‖smoothFormToAlternatingH1 g 2 α‖ := by
  exact bound_of_quadratic (energyForm g) (smoothFormToAlternatingH1 g 2)
    (fun α => smoothFormToAlternatingH1 g 2 (metricHodgeStarTwoForm g o α))
    (fun _ => norm_sq_le_shiftedPotentialForm _ _ le_rfl _)
    (fun α => energyForm_smooth_star g o α α)

/-- The bounded extension of the geometric star on the original H¹ two-forms. -/
def metricHodgeStarTwoFormH1 :
    (tensorH1AlternatingProjection g 2).range →L[ℝ] (tensorH1AlternatingProjection g 2).range :=
  ((smoothFormToAlternatingH1 g 2).comp (metricHodgeStarTwoForm g o).toLinearMap).extendOfNorm
    (smoothFormToAlternatingH1 g 2)

/-- Its action on the actual smooth dense subspace is the original geometric star. -/
theorem metricHodgeStarTwoFormH1_smoothForm (α : DifferentialForm I M 2) :
    metricHodgeStarTwoFormH1 g o (smoothFormToAlternatingH1 g 2 α) =
      smoothFormToAlternatingH1 g 2 (metricHodgeStarTwoForm g o α) :=
  LinearMap.extendOfNorm_eq (smoothFormToAlternatingH1_denseRange g 2) (starH1_bound g o) α

/-- The energy-space and L² stars agree under the original inclusion. -/
theorem metricHodgeStarTwoFormH1_inclusion (u : (tensorH1AlternatingProjection g 2).range) :
    alternatingTensorInclusion g 2 (metricHodgeStarTwoFormH1 g o u) =
      metricHodgeStarTwoFormL2 g o (alternatingTensorInclusion g 2 u) := by
  refine (smoothFormToAlternatingH1_denseRange g 2).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun α => ?_)
  rw [metricHodgeStarTwoFormH1_smoothForm, alternatingTensorInclusion_smoothFormToAlternatingH1,
    alternatingTensorInclusion_smoothFormToAlternatingH1, metricHodgeStarTwoFormL2_smoothForm]

/-- The full energy-space action is an involution. -/
theorem metricHodgeStarTwoFormH1_apply_twice (u : (tensorH1AlternatingProjection g 2).range) :
    metricHodgeStarTwoFormH1 g o (metricHodgeStarTwoFormH1 g o u) = u := by
  refine (smoothFormToAlternatingH1_denseRange g 2).induction_on u
    (isClosed_eq (by fun_prop) continuous_id) (fun α => ?_)
  rw [metricHodgeStarTwoFormH1_smoothForm, metricHodgeStarTwoFormH1_smoothForm,
    metricHodgeStarTwoForm_apply_twice]

/-- The curvature-shifted form is invariant under star on the entire energy space. -/
theorem shiftedPotentialForm_hodgeStarH1 (u v : (tensorH1AlternatingProjection g 2).range) :
    shiftedPotentialForm (alternatingTensorInclusion g 2) (alternatingL2TwoFormCurvaturePotential g)
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
        (metricHodgeStarTwoFormH1 g o u) (metricHodgeStarTwoFormH1 g o v) =
      shiftedPotentialForm (alternatingTensorInclusion g 2)
        (alternatingL2TwoFormCurvaturePotential g)
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) u v := by
  let Q := energyForm g
  let S := metricHodgeStarTwoFormH1 g o
  change Q (S u) (S v) = Q u v
  revert v
  refine (smoothFormToAlternatingH1_denseRange g 2).induction_on u ?_ (fun α v => ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)
  · refine (smoothFormToAlternatingH1_denseRange g 2).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun β => ?_)
    dsimp only [S]
    rw [metricHodgeStarTwoFormH1_smoothForm, metricHodgeStarTwoFormH1_smoothForm]
    exact energyForm_smooth_star g o α β

end IndexTheory.Analysis
