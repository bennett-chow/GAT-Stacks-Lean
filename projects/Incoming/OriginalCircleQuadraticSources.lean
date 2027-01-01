/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCircleQuadratic
import OriginalCircleTraceSources

/-! # The smooth circle limit at a regular point -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Only local twice continuous real differentiability is used for
the directional test. No common smooth neighborhood is required. -/
def nativeCircleHessianContract : Prop :=
  ∀ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 →
    let B := fderiv ℝ (fderiv ℝ g) 0
    Tendsto (fun h => Real.circleAverage (fun z => g z - g 0) 0 h / h ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((B 1 1 + B Complex.I Complex.I) / 4))

open Metric

private theorem radial_remainder (g : ℂ → ℝ) (hg : ContDiffAt ℝ 2 g 0)
    (ε : ℝ) (hε : 0 < ε) :
    let A := fderiv ℝ g 0
    let B := fderiv ℝ (fderiv ℝ g) 0
    ∀ᶠ z in 𝓝 (0 : ℂ), |g z - g 0 - (A z + B z z / 2)| ≤ ε * ‖z‖ ^ 2 := by
  intro A B
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (by norm_num)
  have hB : HasFDerivAt (fderiv ℝ g) B 0 :=
    (h2.differentiableAt (by norm_num)).hasFDerivAt
  have he : ∀ᶠ w in 𝓝 (0 : ℂ),
      ‖fderiv ℝ g w - A - B w‖ ≤ ε * ‖w‖ := by
    simpa only [zero_add] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp hB).def hε
  obtain ⟨δ, hδ, h⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hg.eventually (by norm_num)).and he)
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
  have ht (t : ℝ) (h' : t ∈ Icc (0 : ℝ) 1) : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h'.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h'.2
  have hmem (t : ℝ) (h' : t ∈ Icc (0 : ℝ) 1) : t • z ∈ ball (0 : ℂ) δ := by
    simp only [mem_ball, dist_zero_right] at hz ⊢
    exact (ht t h').trans_lt hz
  let P := fun t : ℝ => g (t • z) - (t * A z + t ^ 2 * B z z / 2)
  let V := fun t : ℝ => (fderiv ℝ g (t • z) - A - B (t • z)) z
  have hd (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : HasDerivAt P (V t) t := by
    have hz' : HasDerivAt (fun r : ℝ => r • z) z t := by
      simpa using (hasDerivAt_id' t).smul_const z
    have hdg := ((h _ (hmem t ht')).1.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := hdg.comp_hasDerivAt t hz'
    have hid := hasDerivAt_id' t
    have hu := hcomp.sub ((hid.mul_const (A z)).add (((hid.pow 2).mul_const (B z z)).div_const 2))
    convert hu using 1
    · funext a
      simp [P]
    · unfold V
      simp only [sub_apply, map_smul, smul_apply, smul_eq_mul]
      ring
  have hb (t : ℝ) (ht' : t ∈ Ico (0 : ℝ) 1) : ‖V t‖ ≤ ε * ‖z‖ ^ 2 := by
    have ht'' := Ico_subset_Icc_self ht'
    refine ((fderiv ℝ g (t • z) - A - B (t • z)).le_opNorm z).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h _ (hmem t ht'')).2.trans
      (mul_le_mul_of_nonneg_left (ht t ht'') hε.le)) (norm_nonneg _)
  have hv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht' => (hd t ht').hasDerivWithinAt) hb
  simpa [P, Real.norm_eq_abs, sub_right_comm (g z) (g 0)] using hv

/-- At each regular point take the local differentiability radius
before the angular average. This radius may depend on the point. -/
theorem native_circle_hessian : nativeCircleHessianContract := by
  intro g hg B
  refine native_circle_quadratic (fun z => g z - g 0) (fderiv ℝ g 0) B ?_
    (radial_remainder g hg)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually (by norm_num))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with r hr hrδ
  have hr' : 0 < r := hr
  apply ContinuousOn.circleIntegrable hr'.le
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) δ := by rw [mem_ball, mem_sphere.mp hz]; exact hrδ
  exact ((h z hz').continuousAt.sub continuousAt_const).continuousWithinAt

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_circle_hessian))

end DifferentialGeometry.PDE.RicciFlow
end
