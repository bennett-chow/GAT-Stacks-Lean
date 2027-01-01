/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.HorizontalCurvature

/-! # Curvature estimates for every component with a normal index -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

namespace NormalEndChart
variable (C : NormalEndChart g f)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop

/-- Every component containing the normalized gradient direction is of order
at most inverse radius to the power three halves. -/
theorem ScaledCurvatureEstimates.normal_curvature_slots (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      1/2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
      gradFun g f (C.chart x) = q • e 0 → ∀ i j k l : Fin 4,
      i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 →
      (metricRm04StandardAt g (C.chart x) (e i) (e j) (e k) (e l))^2 ≤ K / ‖x‖^3 := by
  obtain ⟨A, hA, ha⟩ := hc.curvature_gradient_decay C hs
  refine ⟨4*A, by positivity, ?_⟩
  filter_upwards [ha] with x hgrad
  intro q e hq he hX
  let y := C.chart x
  let R := metricRm04StandardAt g y
  have h : IsAlgCurvForm R := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g y)
  have hu (i) : g.inner y (e i) (e i) = 1 := by simpa only [ite_true] using he i i
  have h₀ (i j k) : R (e i) (e j) (e k) (e 0) ^ 2 ≤ 4*A / ‖x‖^3 := by
    have hd := hgrad (e i) (e j) (e k) (hu i) (hu j) (hu k)
    change R (e i) (e j) (e k) (gradFun g f y) ^ 2 ≤ _ at hd
    rw [hX] at hd
    have hsm : R (e i) (e j) (e k) (q • e 0) = q * R (e i) (e j) (e k) (e 0) := by
      calc
        _ = R (e k) (q • e 0) (e i) (e j) := h.pair_swap ..
        _ = -R (q • e 0) (e k) (e i) (e j) := h.anti_first ..
        _ = -(q * R (e 0) (e k) (e i) (e j)) := by rw [h.smul_left]
        _ = q * R (e k) (e 0) (e i) (e j) := by rw [h.anti_first (e 0)]; ring
        _ = _ := by rw [h.pair_swap (e k) (e 0)]
    rw [hsm, mul_pow] at hd
    have hq' : 1/4 ≤ q^2 := by
      have h := mul_self_le_mul_self (by norm_num : 0 ≤ (1/2 : ℝ)) hq
      linarith only [h]
    rw [mul_div_assoc]
    linarith only [hd, mul_le_mul_of_nonneg_right hq' (sq_nonneg (R (e i) (e j) (e k) (e 0)))]
  have h₁ (i j l) : R (e i) (e j) (e 0) (e l) ^ 2 ≤ 4*A / ‖x‖^3 := by
    rw [h.anti_last (e i) (e j) (e 0), neg_sq]
    exact h₀ i j l
  intro i j k l hindex
  change R (e i) (e j) (e k) (e l) ^ 2 ≤ _
  rcases hindex with hi | hj | hk | hl
  · subst i; rw [h.pair_swap]; exact h₁ k l j
  · subst j; rw [h.pair_swap]; exact h₀ k l i
  · subst k; exact h₁ i j l
  · subst l; exact h₀ i j k

/-- After cylindrical rescaling all slots containing the normal tend uniformly to zero. -/
theorem ScaledCurvatureEstimates.normal_curvature_rescaled_small (hc : C.ScaledCurvatureEstimates)
    (hs : SteadySolitonEquations g f) :
    ∀ δ > 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      1/2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
      gradFun g f (C.chart x) = q • e 0 → ∀ i j k l : Fin 4,
      i = 0 ∨ j = 0 ∨ k = 0 ∨ l = 0 →
      |‖x‖ * metricRm04StandardAt g (C.chart x) (e i) (e j) (e k) (e l)| ≤ δ := by
  obtain ⟨K, _, hk⟩ := hc.normal_curvature_slots C hs
  have hlim : Tendsto (fun x => K / ‖x‖) L∞ (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_comap
  intro δ hδ
  filter_upwards [hk, hlim.eventually (gt_mem_nhds (sq_pos_of_pos hδ)),
    tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hK hr
  intro q e hq he hX i j k l hidx
  apply le_of_sq_le_sq _ hδ.le
  rw [sq_abs, mul_pow]
  apply (mul_le_mul_of_nonneg_left (hx q e hq he hX i j k l hidx) (sq_nonneg ‖x‖)).trans
  rw [show ‖x‖^2*(K / ‖x‖^3) = K/‖x‖ by field_simp [hr.ne']]
  exact hK.le

end NormalEndChart
end BryantBlueprint
