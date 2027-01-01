/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import RicciFlow.Geometry.Flow.RicciFlow.NativeLowerFatou

/-! # Angular cancellation in a real quadratic expansion -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The linear term disappears. A quarter turn gives the real
trace with coefficient one quarter for the Hessian convention. -/
def nativeCircleQuadraticContract : Prop :=
  ∀ (g : ℂ → ℝ) (A : ℂ →L[ℝ] ℝ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ),
    (∀ᶠ h in 𝓝[>] (0 : ℝ), CircleIntegrable g 0 h) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : ℂ),
      |g z - (A z + B z z / 2)| ≤ ε * ‖z‖ ^ 2) →
    Tendsto (fun h => Real.circleAverage g 0 h / h ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((B 1 1 + B Complex.I Complex.I) / 4))

open Complex Metric

private theorem quarter_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (z : ℂ) :
    B z z + B (z * I) (z * I) = ‖z‖ ^ 2 * (B 1 1 + B I I) := by
  have he : z = z.re • (1 : ℂ) + z.im • I := by
    apply Complex.ext <;> simp
  have hi : z * I = (-z.im) • (1 : ℂ) + z.re • I := by
    apply Complex.ext <;> simp
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by linarith only [sq_norm_sub_sq_re z]
  rw [hi, hn]
  conv_lhs => lhs; rw [he]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem quadratic_average (A : ℂ →L[ℝ] ℝ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℝ) :
    Real.circleAverage (fun z => A z + B z z / 2) 0 r = (B 1 1 + B I I) / 4 * r ^ 2 := by
  let P := fun z => A z + B z z / 2
  let Q := fun z => B z z
  have hp : Continuous P := by unfold P; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have hneg : Real.circleAverage (fun z => P (-z)) 0 r = Real.circleAverage P 0 r := by
    conv_rhs => rw [← Real.circleAverage_neg_radius]
    simp [Real.circleAverage_def, circleMap]
  have hrot : Real.circleAverage (fun z => Q (z * I)) 0 r = Real.circleAverage Q 0 r := by
    have he (θ : ℝ) : circleMap 0 r θ * I = circleMap 0 r (θ + Real.pi / 2) := by
      simpa [circleMap_pi_div_two] using circleMap_zero_mul r 1 θ (Real.pi / 2)
    rw [Real.circleAverage_eq_integral_add (f := Q) (Real.pi / 2), Real.circleAverage_def]
    simp_rw [he]
  have hsum : Real.circleAverage P 0 r + Real.circleAverage P 0 r =
      Real.circleAverage Q 0 r := by
    conv_lhs => rhs; rw [← hneg]
    have hn : Continuous (fun z => P (-z)) := hp.comp continuous_neg
    rw [← Real.circleAverage_fun_add hp.continuousOn.circleIntegrable'
      hn.continuousOn.circleIntegrable']
    apply Real.circleAverage_congr_sphere
    intro z _
    change A z + B z z / 2 + (A (-z) + B (-z) (-z) / 2) = B z z
    simp only [map_neg, neg_apply, neg_neg]
    ring
  have ht : Real.circleAverage Q 0 r + Real.circleAverage Q 0 r =
      r ^ 2 * (B 1 1 + B I I) := by
    conv_lhs => rhs; rw [← hrot]
    have hn : Continuous (fun z => Q (z * I)) := hq.comp (continuous_id.mul continuous_const)
    rw [← Real.circleAverage_fun_add hq.continuousOn.circleIntegrable'
      hn.continuousOn.circleIntegrable']
    apply Real.circleAverage_const_on_circle
    intro z hz
    have hzr : ‖z‖ = |r| := by simpa only [mem_sphere, dist_zero_right] using hz
    simpa only [hzr, sq_abs] using quarter_trace B z
  change Real.circleAverage P 0 r = _
  linarith only [hsum, ht]

/-- Average the error only after fixing a small ball on which the
quadratic approximation has the requested relative accuracy. -/
theorem native_circle_quadratic : nativeCircleQuadraticContract := by
  intro g A B hi he
  let P := fun z => A z + B z z / 2
  have hp : Continuous P := by unfold P; fun_prop
  let b := (B 1 1 + B I I) / 4
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.mp (he (ε / 2) (half_pos hε))
  filter_upwards [hi, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with r hg hr hrδ
  have hr0 : 0 < r := hr
  have hr' : r < δ := hrδ
  have hiP : CircleIntegrable P 0 r := hp.continuousOn.circleIntegrable'
  have ha : |Real.circleAverage (g - P) 0 r| ≤ ε / 2 * r ^ 2 := by
    refine Real.abs_circleAverage_le_circleAverage_abs.trans
      (Real.circleAverage_mono_on_of_le_circle (hg.sub hiP).abs ?_)
    intro z hz
    have hzr : ‖z‖ = r := by simpa [abs_of_pos hr0] using hz
    have hzb : z ∈ ball (0 : ℂ) δ := by simpa [mem_ball, hzr] using hr'
    exact (h z hzb).trans_eq (by rw [hzr])
  have hb : Real.circleAverage P 0 r = b * r ^ 2 := quadratic_average A B r
  rw [Real.circleAverage_sub hg hiP, hb, mul_comm b] at ha
  change dist (Real.circleAverage g 0 r / r ^ 2) b < ε
  rw [Real.dist_eq, div_sub' (by positivity : r ^ 2 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < r ^ 2)]
  exact (div_lt_iff₀ (by positivity : 0 < r ^ 2)).mpr
    (ha.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity)))

end DifferentialGeometry.PDE.RicciFlow
end
