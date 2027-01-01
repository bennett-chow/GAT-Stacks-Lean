/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalCurvatureSlots
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ReactionSplitting

/-! # The normal curvature and scalar derivative entering the pinching estimate

The rescaled curvature derivatives give the initial half-power estimates. Subsequent
improvements can be inserted into the same reaction and maximum-principle argument.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [T3Space M] in
/-- Bounds on the two geometric source terms, measured in the normalized gradient frame. -/
def NormalSourceDecay (a : ℝ) : Prop :=
  ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
    1 / 2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
    gradFun g f (C.chart x) = q • e 0 →
    (∀ i, ‖x‖ * |mvfderiv I₄ (metricScalarAt g) (C.chart x) (e i)| ≤ K * ‖x‖ ^ (-a)) ∧
    (∀ i j, ‖x‖ * |metricRm04StandardAt g (C.chart x) (e i) (e 0) (e 0) (e j)| ≤ K * ‖x‖ ^ (-a))

private theorem half_power {r z K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hz : z ^ 2 ≤ K / r ^ 3) :
    r * |z| ≤ √K * r ^ (-(1/2 : ℝ)) := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hr.le _))
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hK, ← Real.rpow_mul_natCast hr.le]
  norm_num
  apply (mul_le_mul_of_nonneg_left hz (sq_nonneg r)).trans_eq
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']

/-- Initial source bounds from Codazzi and the derivative of scalar curvature. -/
theorem ScaledCurvatureEstimates.normalSourceDecay_half (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) : C.NormalSourceDecay (1/2) := by
  obtain ⟨A, hA, ha⟩ := hc.scalar_differential_sq C
  obtain ⟨B, hB, hb⟩ := hc.normal_curvature_slots C hs
  refine ⟨max (√A) (√B), (Real.sqrt_nonneg _).trans (le_max_left ..), ?_⟩
  filter_upwards [ha, hb, tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hy hr
  intro q e hq he hX
  have hu i : g.inner (C.chart x) (e i) (e i) = 1 := by simpa only [ite_true] using he i i
  constructor
  · intro i
    have hi := hx (e i)
    rw [hu, mul_one] at hi
    apply (half_power hr hA hi).trans
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hr.le _)
  · intro i j
    have hi := hy q e hq he hX i 0 0 j (Or.inr (Or.inl rfl))
    apply (half_power hr hB hi).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hr.le _)

end BryantBlueprint.NormalEndChart
