/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicJointRadiusCutoff
import DifferentialGeometry.Geometry.Metric.LipschitzApproximation

/-! # Joint radius cutoffs from local coordinate approximations

Local approximations are glued before applying the scalar cutoff profile.
This avoids a separate global intrinsic-distance theorem for the raw phase.
The local derivative estimate has one constant on the entire covered state;
only neighborhoods and approximation choices depend on the point.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Uniform local smoothing of the actual phase suffices for one global,
jointly smooth cutoff. There is no global distance, completeness, or compact
support premise. The local approximants are permitted to vary by patch. -/
theorem exists_joint_radius_cutoff_of_local_phase_approximation
    (G : SmoothRiemannianMetric I M) (R : M → ℝ≥0∞) {r : ℝ} (hr : 0 < r)
    (L : ℝ) (hL : 1 ≤ L)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - characteristicRadiusPhase r (R y)| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (G.inner y v v)) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, R x ≤ ENNReal.ofReal r → η x = 0) ∧
      (∀ x, ENNReal.ofReal (2 * r) ≤ R x → η x = 1) ∧
      ∀ x (v : TangentSpace I x), |mvfderiv I η x v| ≤
        (Closing.splittingTrajectorySpatialCutoffConstant * L) * Real.sqrt (G.inner x v v) := by
  let D := Classical.choose Real.exists_pos_deriv_smoothCutoff_bound
  have positive : 0 < D := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).1
  have profileBound := (Classical.choose_spec Real.exists_pos_deriv_smoothCutoff_bound).2
  obtain ⟨h, smooth, error, derivative⟩ :=
    exists_contMDiff_approx_with_mvfderiv_bound_of_local G
      (fun x => characteristicRadiusPhase r (R x)) L hlocal (ε := 1 / 8) (by norm_num)
  let ψ : ℝ → ℝ := fun z => 1 - Real.smoothCutoff (1 / 4) (3 / 4) z
  have smoothψ : ContDiff ℝ ∞ ψ := contDiff_const.sub (Real.contDiff_smoothCutoff _ _)
  let η : M → ℝ := fun x => ψ (h x)
  have smoothη : ContMDiff I 𝓘(ℝ) ∞ η := smoothψ.contMDiff.comp smooth
  refine ⟨η, smoothη, ?_, ?_, ?_, ?_⟩
  · intro x
    have range := Real.smoothCutoff_mem_Icc (1 / 4) (3 / 4) (h x)
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (h x) ∈ Icc 0 1
    constructor <;> linarith [range.1, range.2]
  · intro x hx
    have phase := characteristicRadiusPhase_nonpos_of_radius_le hr hx
    have near := (abs_le.mp (error x)).2
    have left : h x ≤ 1 / 4 := by linarith
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (h x) = 0
    rw [Real.smoothCutoff_eq_one (by norm_num) left, sub_self]
  · intro x hx
    have phase := characteristicRadiusPhase_eq_one_of_radius_ge hr hx
    have near := (abs_le.mp (error x)).1
    have right : 3 / 4 ≤ h x := by linarith
    change 1 - Real.smoothCutoff (1 / 4) (3 / 4) (h x) = 1
    rw [Real.smoothCutoff_eq_zero (by norm_num) right, sub_zero]
  · intro x v
    have grad : Real.sqrt (normGradSqFun G h x) ≤ L + 1 := by
      let w := gradientFun G h x
      have bound := derivative x w
      rw [← inner_gradientFun G h x w, abs_of_nonneg (metric_inner_self_nonneg G x w)] at bound
      have square := Real.sq_sqrt (metric_inner_self_nonneg G x w)
      change Real.sqrt (G.inner x w w) ≤ L + 1
      have nonnegative := Real.sqrt_nonneg (G.inner x w w)
      nlinarith
    have profile : |deriv ψ (h x)| ≤ 2 * D := by
      have bound := profileBound (1 / 4) (3 / 4) (by norm_num) (h x)
      have equal : deriv ψ (h x) = -deriv (Real.smoothCutoff (1 / 4) (3 / 4)) (h x) := by
        have formula : ψ = (fun _ : ℝ => (1 : ℝ)) - Real.smoothCutoff (1 / 4) (3 / 4) := rfl
        rw [formula]
        simpa only [zero_sub] using ((hasDerivAt_const (h x) (1 : ℝ)).sub
          ((Real.contDiff_smoothCutoff _ _).differentiable (by simp) (h x)).hasDerivAt).deriv
      rw [equal, abs_neg]
      exact bound.trans_eq (by ring)
    have gradη : Real.sqrt (normGradSqFun G η x) ≤
        Closing.splittingTrajectorySpatialCutoffConstant * L := by
      change Real.sqrt (normGradSqFun G (fun x => ψ (h x)) x) ≤ _
      rw [sqrt_normGradSqFun_comp G (smooth.mdifferentiable (by simp) x)
        (smoothψ.differentiable (by simp) (h x))]
      calc
        _ ≤ (2 * D) * (L + 1) := mul_le_mul profile grad (Real.sqrt_nonneg _) (by positivity)
        _ ≤ Closing.splittingTrajectorySpatialCutoffConstant * L := by
          change (2 * D) * (L + 1) ≤ (10 * D) * L
          nlinarith
    rw [← inner_gradientFun G η x v]
    exact (G.abs_metric_inner_le_sqrt_metric_quadratic x (gradientFun G η x) v).trans
      (mul_le_mul_of_nonneg_right gradη (Real.sqrt_nonneg _))

end RicciFlow.VolumeDichotomy
