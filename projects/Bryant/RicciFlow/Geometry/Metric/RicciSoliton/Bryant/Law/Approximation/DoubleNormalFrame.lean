/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DoubleNormal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.HorizontalCurvature

/-! # Quantitative adapted-frame double-normal curvature and radial scalar derivative -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- Both normal factors may be divided out uniformly. Taking the Ricci trace also
bounds the radial component of the scalar differential at order inverse potential squared. -/
theorem ScaledCurvatureEstimates.double_normal_frame (hc : C.ScaledCurvatureEstimates)
    (hs : PositiveSolitonChart g f) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ (q : ℝ) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart x))),
      1 / 2 ≤ q → BryantComparison.IsMetricOrthonormal g (C.chart x) e →
      gradFun g f (C.chart x) = q • e 0 →
      ‖x‖ ^ 2 * |mvfderiv I₄ (metricScalarAt g) (C.chart x) (e 0)| ≤ K ∧
      ∀ i j, ‖x‖ ^ 2 * |metricRm04StandardAt g (C.chart x) (e i) (e 0) (e 0) (e j)| ≤ K := by
  obtain ⟨A,hA,hA'⟩ := hc.curvature_double_gradient C hs
  refine ⟨32*A,by positivity,?_⟩
  filter_upwards [hA'] with x h
  intro q e hq he hX
  let y := C.chart x
  let r := ‖x‖
  let R := metricRm04StandardAt g y
  have hu (i) : g.inner y (e i) (e i) = 1 := by simpa only [ite_true] using he i i
  have hsym : IsAlgCurvForm R := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g y)
  have hscale (a b c d : TangentSpace I₄ y) : R a (q • b) c d = q * R a b c d := by
    rw [hsym.anti_first a,hsym.smul_left,hsym.anti_first b]; ring
  have hq₀ : 0 < q := by linarith only [hq]
  have hqm : q^2 * g.inner y (e 0) (e 0) = g.inner y (gradFun g f y) (gradFun g f y) := by
    rw [hX]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hu,mul_one] at hqm
  have hq₁ : q ≤ 1 := by nlinarith only [hqm,hs.hamilton y,hs.scalar_pos y]
  have hq₂ : 1/4 ≤ q^2 := by nlinarith only [hq,sq_nonneg (q-1/2)]
  have hentry (i j) : r^2 * |R (e i) (e 0) (e 0) (e j)| ≤ 4*A := by
    have H := h (e i) (e j) (hu i) (hu j)
    change r^2 * |R (e i) (gradFun g f y) (e j) (gradFun g f y)| ≤ A at H
    rw [hX,hscale,hsym.pair_swap (e i) (e 0),hscale,hsym.pair_swap (e j) (e 0),
      hsym.anti_last (e i) (e 0) (e j),abs_mul,abs_mul,abs_neg,abs_of_pos hq₀] at H
    nlinarith only [H,mul_le_mul_of_nonneg_right hq₂
      (mul_nonneg (sq_nonneg r) (abs_nonneg (R (e i) (e 0) (e 0) (e j))))]
  refine ⟨?_,fun i j => (hentry i j).trans (by linarith only [hA])⟩
  have hd := BryantComparison.Local.scalar_differential hs y (e 0)
  change mvfderiv I₄ (metricScalarAt g) y (e 0) = -2*ricciTensor g y (gradFun g f y) (e 0) at hd
  rw [hX,map_smul] at hd
  change _ = -2*(q*ricciTensor g y (e 0) (e 0)) at hd
  rw [ricci_eq_frame_trace g y e he] at hd
  have hsum : r^2 * |∑ i, R (e i) (e 0) (e 0) (e i)| ≤ 16*A := by
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (sq_nonneg r)).trans
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin 4, 4*A := Finset.sum_le_sum fun i _ => hentry i i
      _ = _ := by simp; ring
  rw [hd,abs_mul,abs_mul,abs_of_pos hq₀]
  norm_num
  have hj := mul_le_mul_of_nonneg_right hq₁
    (mul_nonneg (sq_nonneg r) (abs_nonneg (∑ i, R (e i) (e 0) (e 0) (e i))))
  change r^2 * (2 * (q * |∑ i, R (e i) (e 0) (e 0) (e i)|)) ≤ 32*A
  nlinarith only [hj,hsum]

end BryantBlueprint.NormalEndChart
