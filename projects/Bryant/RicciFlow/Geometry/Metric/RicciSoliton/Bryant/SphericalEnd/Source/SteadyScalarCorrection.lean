/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarMoment

/-! # A time-dependent barrier for the integrated scalar curvature error

If `LR ≤ −R²/2`, then `2 log(1+tR/2)` has parabolic defect at least R.
This controls the characteristic functions of the steady potential directly.
-/
noncomputable section
open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

omit [T3Space M] [SigmaCompactSpace M] in
private def positiveLog (u : C^∞⟮I₄, M; ℝ⟯) (hp : ∀ x, 0 < u x) : C^∞⟮I₄, M; ℝ⟯ :=
  ⟨fun y => Real.log (u y), fun y =>
    (Real.contDiffAt_log.mpr (hp y).ne').comp_contMDiffAt (u.contMDiff y)⟩

omit [SigmaCompactSpace M] in
/-- Logarithmic concavity for the actual manifold drift operator. -/
theorem weighted_log_le (u : C^∞⟮I₄, M; ℝ⟯) (hp : ∀ x, 0 < u x) (x : M) :
    weightedLaplacian g (-f) (positiveLog u hp) x ≤
      (u x)⁻¹ * weightedLaplacian g (-f) u x := by
  rw [← steadyHeatOperator_eq_weighted,← steadyHeatOperator_eq_weighted]
  change laplacian (LeviCivita g) g (fun y => Real.log (u y)) x +
    g.inner x (gradFun g f x) (gradientFun g (fun y => Real.log (u y)) x) ≤ _
  rw [laplacian_log (LeviCivita g) g (u.contMDiff.mdifferentiable (by simp)) hp
    (gradientFun_mdiffAt g u.contMDiff x),gradientFun_log g
    (u.contMDiff.mdifferentiable (by simp) x) (hp x),map_smul,smul_eq_mul]
  have h : 0 ≤ ((u x)^2)⁻¹ * g.inner x (gradientFun g u x) (gradientFun g u x) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (metric_inner_self_nonneg g x _)
  linarith only [h]

omit [T3Space M] [SigmaCompactSpace M] in
/-- The nonnegative scalar correction for all real arguments, with zero
value to the left of the initial time. -/
def scalarHeatCorrection (R : C^∞⟮I₄, M; ℝ⟯) (hn : ∀ x, 0 ≤ R x) (t : ℝ) :
    C^∞⟮I₄, M; ℝ⟯ :=
  let U : C^∞⟮I₄, M; ℝ⟯ := ContMDiffMap.const 1 + (max t 0 / 2) • R
  let hU (x : M) : 0 < U x := by
    change 0 < 1 + (max t 0 / 2) * R x
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (hn x))
  (2 : ℝ) • positiveLog U hU

omit [T3Space M] [SigmaCompactSpace M] [IsManifold I₄ ∞ M] in
theorem scalarHeatCorrection_apply (R : C^∞⟮I₄, M; ℝ⟯) (hn : ∀ x, 0 ≤ R x) (t : ℝ) (x : M) :
    scalarHeatCorrection R hn t x = 2 * Real.log (1 + (max t 0 / 2) * R x) := rfl

omit [SigmaCompactSpace M] in
/-- The correction absorbs one full scalar factor at every positive elapsed
time. No derivative estimate on the scalar curvature is required. -/
theorem weighted_scalarHeatCorrection_add_le (R : C^∞⟮I₄, M; ℝ⟯) (hn : ∀ x, 0 ≤ R x)
    (hL : ∀ x, weightedLaplacian g (-f) R x ≤ -(R x) ^ 2 / 2) {t : ℝ} (ht : 0 ≤ t) (x : M) :
    weightedLaplacian g (-f) (scalarHeatCorrection R hn t) x + R x ≤ R x / (1 + t / 2 * R x) := by
  let U : C^∞⟮I₄, M; ℝ⟯ := ContMDiffMap.const 1 + (max t 0 / 2) • R
  have hux (y : M) : U y = 1 + (t / 2)*R y := by change 1+(max t 0 / 2)*R y = _; rw [max_eq_left ht]
  have hu (y : M) : 0 < U y := by
    rw [hux]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (hn y))
  have hh := weighted_log_le g f U hu x
  have he : weightedLaplacian g (-f) U x = (t / 2)*weightedLaplacian g (-f) R x := by
    dsimp only [U]
    rw [weightedLaplacian_add,weightedLaplacian_const_smul,weightedLaplacian_const,zero_add,
      max_eq_left ht]
  rw [he] at hh
  unfold scalarHeatCorrection
  rw [weightedLaplacian_const_smul]
  have hpos := hu x
  have h := mul_le_mul_of_nonneg_left (hL x) (show 0 ≤ t/2 by positivity)
  have hw := hh.trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le))
  generalize hew : weightedLaplacian g (-f) _ x = w at hw ⊢
  rw [← hux]
  apply (le_div_iff₀ hpos).mpr
  rw [← div_eq_inv_mul] at hw
  have h' := (le_div_iff₀ hpos).mp hw
  calc
    _ = 2 * (w * U x) + R x * U x := by ring
    _ ≤ 2 * (t / 2 * (-(R x) ^ 2 / 2)) + R x * U x := by linarith
    _ = _ := by rw [hux]; ring

omit [T3Space M] [SigmaCompactSpace M] [IsManifold I₄ ∞ M] in
theorem hasDerivAt_scalarHeatCorrection (R : C^∞⟮I₄, M; ℝ⟯) (hn : ∀ x, 0 ≤ R x) {t : ℝ}
    (ht : 0 < t) (x : M) : HasDerivAt (fun r => scalarHeatCorrection R hn r x)
      (R x / (1 + (t / 2)*R x)) t := by
  have hp : 0 < 1 + (t / 2)*R x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (hn x))
  have h := (((((hasDerivAt_id t).div_const 2).mul_const (R x)).const_add 1).log hp.ne').const_mul 2
  have heq : HasDerivAt (fun r : ℝ => 2*Real.log (1+r/2*R x)) (R x / (1 + t/2*R x)) t := by
    convert h using 1 <;> first | rfl | dsimp; ring
  apply heq.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  rw [scalarHeatCorrection_apply,max_eq_left hr.le]

end BryantBlueprint.SphericalEnd
