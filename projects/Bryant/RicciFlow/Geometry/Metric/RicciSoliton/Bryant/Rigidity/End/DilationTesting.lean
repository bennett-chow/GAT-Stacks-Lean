/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ShellDistributions
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RadialTransport
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Dilation estimates for shell-supported tests

A uniform weighted integral controls all dilates of a test in a distant unit ball.
This is the change of variables needed for integrating mixed transport from infinity.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Exponential weighted mass controls a dilated shell test uniformly. The full
Jacobian contributes a factor at most one for outward dilations. -/
theorem abs_integral_dilated_test_le {u ψ : E → ℝ} {b K t : ℝ} {x : E}
    (hb : 0 < b) (hi : Integrable (fun z => Real.exp (b * ‖z‖) * |u z|) μ)
    (hs : support ψ ⊆ closedBall x 1) (hK : ∀ y, |ψ y| ≤ K) (ht : 1 ≤ t) :
    |∫ y, ψ y * u (t • y) ∂μ| ≤
      K * (∫ z, Real.exp (b * ‖z‖) * |u z| ∂μ) * Real.exp (-b * t * (‖x‖ - 1)) := by
  let F (z : E) := Real.exp (b * ‖z‖) * |u z|
  let c := K * Real.exp (-b * t * (‖x‖ - 1))
  have hK₀ := (abs_nonneg (ψ x)).trans (hK x)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hc : 0 ≤ c := mul_nonneg hK₀ (Real.exp_pos _).le
  have hI : Integrable (fun y : E => F (t • y)) μ := hi.comp_smul ht₀.ne'
  have h := norm_integral_le_of_norm_le (f := fun y => ψ y * u (t • y)) (hI.const_mul c)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      change |ψ y| * |u (t • y)| ≤ c * (Real.exp (b * ‖t • y‖) * |u (t • y)|)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      by_cases hy : y ∈ closedBall x 1
      · have hd : ‖x‖ - 1 ≤ ‖y‖ := by
          have hd := mem_closedBall.mp hy
          rw [dist_comm, dist_eq_norm] at hd
          linarith only [norm_sub_norm_le x y, hd]
        have hne : 0 ≤ -b * t * (‖x‖ - 1) + b * ‖t • y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
          nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hb.le ht₀.le)]
        change |ψ y| ≤ K * Real.exp _ * Real.exp _
        rw [mul_assoc, ← Real.exp_add]
        exact (hK y).trans (le_mul_of_one_le_right hK₀ (Real.one_le_exp_iff.mpr hne))
      · rw [notMem_support.mp (fun h => hy (hs h)), abs_zero]
        exact mul_nonneg hc (Real.exp_pos _).le)
  rw [Real.norm_eq_abs, integral_const_mul, Measure.integral_comp_smul_of_nonneg μ F t
    (hR := ht₀.le)] at h
  have hp : 1 ≤ t ^ Module.finrank ℝ E := one_le_pow₀ ht
  have hf : 0 ≤ ∫ z, F z ∂μ :=
    integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hj : (t ^ Module.finrank ℝ E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  change _ ≤ c * ((t ^ Module.finrank ℝ E)⁻¹ * ∫ z, F z ∂μ) at h
  calc
    _ ≤ c * ((t ^ Module.finrank ℝ E)⁻¹ * ∫ z, F z ∂μ) := h
    _ ≤ c * (1 * ∫ z, F z ∂μ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hf) hc
    _ = _ := by simp only [c, F, one_mul]; ring

/-- Differentiation under a shell test along outward dilations. Smoothness is only
required in a compact range of dilated test supports. -/
theorem hasDerivAt_integral_dilated_test {u ψ : E → ℝ} {x : E} {t : ℝ}
    (hψ : Continuous ψ) (hs : support ψ ⊆ closedBall x 1)
    (hu : ∀ q ∈ Icc (t - 1 / 2) (t + 1 / 2), ∀ y ∈ closedBall x 1,
      ContDiffAt ℝ ∞ u (q • y)) :
    HasDerivAt (fun q : ℝ => ∫ y, ψ y * u (q • y) ∂μ)
      (∫ y, ψ y * fderiv ℝ u (t • y) y ∂μ) t := by
  let B := closedBall x 1
  let I := Icc (t - 1 / 2) (t + 1 / 2)
  let F (q : ℝ) (y : E) := ψ y * u (q • y)
  let F' (q : ℝ) (y : E) := ψ y * fderiv ℝ u (q • y) y
  have hBc : IsCompact B := isCompact_closedBall x 1
  have hIc : IsCompact I := isCompact_Icc
  have htn : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hFc (q : ℝ) (hq : q ∈ I) : ContinuousOn (F q) B := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    exact hψ.continuousAt.mul
      ((hu q hq y hy).continuousAt.comp (continuous_const_smul q).continuousAt)
  have hFd : ContinuousOn (fun z : ℝ × E => F' z.1 z.2) (I ×ˢ B) := by
    intro p hp
    have hD := ((hu p.1 hp.1 p.2 hp.2).fderiv_right (m := ∞) le_rfl).continuousAt
    have hdil : ContinuousAt (fun z : ℝ × E => z.1 • z.2) p := continuous_smul.continuousAt
    have hDp : ContinuousAt (fun z : ℝ × E => fderiv ℝ u (z.1 • z.2)) p :=
      ContinuousAt.comp_of_eq hD hdil rfl
    have hψp : ContinuousAt (fun z : ℝ × E => ψ z.2) p := hψ.continuousAt.comp
      continuous_snd.continuousAt
    exact (hψp.mul (hDp.clm_apply continuous_snd.continuousAt)).continuousWithinAt
  obtain ⟨A, hA⟩ := (hIc.prod hBc).bddAbove_image hFd.norm
  have htI := mem_of_mem_nhds htn
  have hF'd : ContinuousOn (F' t) B := hFd.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨htI, hy⟩)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict B)
    (F := F) (F' := F') (bound := fun _ => A) htn
    (by
      filter_upwards [htn] with q hq using (hFc q hq).aestronglyMeasurable measurableSet_closedBall)
    ((hFc t htI).integrableOn_compact hBc) (hF'd.aestronglyMeasurable measurableSet_closedBall)
    ((ae_restrict_mem measurableSet_closedBall).mono fun y hy q hq =>
      hA (mem_image_of_mem _ (show (q, y) ∈ I ×ˢ B from ⟨hq, hy⟩)))
    (integrableOn_const hBc.measure_ne_top)
    ((ae_restrict_mem measurableSet_closedBall).mono fun y hy q hq => by
      have hd := ((hu q hq y hy).differentiableAt (by simp)).hasFDerivAt
      simpa only [F, F', Function.comp_apply, one_smul] using
        (hd.comp_hasDerivAt q ((hasDerivAt_id' q).smul_const y)).const_mul (ψ y))
  have he (q : ℝ) : ∫ y in B, F q y ∂μ = ∫ y, ψ y * u (q • y) ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      dsimp only [F]
      rw [notMem_support.mp (fun h => hy (hs h)), zero_mul]
  have he' : ∫ y in B, F' t y ∂μ = ∫ y, ψ y * fderiv ℝ u (t • y) y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      dsimp only [F']
      rw [notMem_support.mp (fun h => hy (hs h)), zero_mul]
  simpa only [he, he'] using H.2

end BryantBlueprint
