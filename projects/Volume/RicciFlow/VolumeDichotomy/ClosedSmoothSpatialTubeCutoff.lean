/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Integration.Convolution.Derivatives
import DifferentialGeometry.Analysis.Integration.Convolution.ConvexRange
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Smooth tube cutoffs with derivative bounds independent of the singular set -/
noncomputable section
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology Convolution ContDiff
namespace RicciFlow.VolumeDichotomy
local notation "V" => EuclideanSpace ℝ (Fin 4)

private theorem convolution_indicator_norm_le {k : V → ℝ} (hk : Integrable k)
    (T : Set V) (x : V) :
    ‖(k ⋆[lsmul ℝ ℝ, volume] (T.indicator (fun _ => (1 : ℝ)))) x‖ ≤ ∫ y, ‖k y‖ := by
  rw [convolution_def]
  apply norm_integral_le_of_norm_le hk.norm
  filter_upwards with y
  by_cases hy : x - y ∈ T <;> simp [hy]

/-- A single mollifier works for arbitrary sets, including nonclosed singular sets.
The first and second directional derivative budgets are fixed before the set is chosen. -/
theorem exists_smooth_unit_tube_cutoffs :
    ∃ (G : V → ℝ) (H : V → V → ℝ), ∀ S : Set V, ∃ u : V → ℝ,
      ContDiff ℝ ∞ u ∧ (∀ x, u x ∈ Icc 0 1) ∧
      (∀ x ∈ thickening 1 S, u x = 1) ∧ (∀ x ∉ thickening 3 S, u x = 0) ∧
      (∀ x v, ‖fderiv ℝ u x v‖ ≤ G v) ∧
      ∀ x v w, ‖fderiv ℝ (fderiv ℝ u) x v w‖ ≤ H v w := by
  let φ : ContDiffBump (0 : V) := ⟨1/2,1,by norm_num,by norm_num⟩
  let k := φ.normed (volume : Measure V)
  have hk : ContDiff ℝ 2 k := φ.contDiff_normed
  have hc : HasCompactSupport k := φ.hasCompactSupport_normed
  let g (v y : V) := fderiv ℝ k y v
  let h (v w y : V) := fderiv ℝ (fderiv ℝ k) y v w
  have ig (v : V) : Integrable (g v) :=
    ((hk.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have ih (v w : V) : Integrable (h v w) :=
    ((((hk.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const).integrable_of_hasCompactSupport
      (((hc.fderiv ℝ).fderiv_apply ℝ v).comp_left (g := fun A : V →L[ℝ] ℝ => A w) rfl)
  refine ⟨fun v => ∫ y, ‖g v y‖,fun v w => ∫ y, ‖h v w y‖,?_⟩
  intro S
  let T := thickening 2 S
  let a := T.indicator (fun _ => (1 : ℝ))
  have meas : MeasurableSet T := isOpen_thickening.measurableSet
  have loc : LocallyIntegrable a volume := continuous_const.locallyIntegrable.indicator meas
  let u := k ⋆[lsmul ℝ ℝ, volume] a
  refine ⟨u,hc.contDiff_convolution_left _ φ.contDiff_normed loc,?_,?_,?_,?_,?_⟩
  · intro x
    apply φ.normed_convolution_mem_of_ae_mem_closed_convex loc (convex_Icc _ _) isClosed_Icc
    filter_upwards with y
    by_cases hy : y ∈ T <;> simp [a,hy]
  · intro x hx
    obtain ⟨z,hz,dx⟩ := mem_thickening_iff.mp hx
    have inside : ball x 1 ⊆ T := fun y hy => mem_thickening_iff.mpr
      ⟨z,hz,(dist_triangle _ x _).trans_lt (by linarith [mem_ball.mp hy])⟩
    have center := inside (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    have same := φ.normed_convolution_eq_right (μ := volume) (g := a) (x₀ := x)
      (fun y hy => by simp [a,inside hy,center])
    simpa only [a,indicator_of_mem center] using same
  · intro x hx
    have outside (y : V) (hy : y ∈ ball x 1) : y ∉ T := by
      intro hT
      obtain ⟨z,hz,dy⟩ := mem_thickening_iff.mp hT
      apply hx
      exact mem_thickening_iff.mpr ⟨z,hz,(dist_triangle _ y _).trans_lt
        (by linarith [mem_ball.mp hy,dist_comm x y])⟩
    have center := outside x (mem_ball_self (by norm_num : (0 : ℝ) < 1))
    have same := φ.normed_convolution_eq_right (μ := volume) (g := a) (x₀ := x)
      (fun y hy => by simp [a,outside y hy,center])
    simpa only [a,indicator_of_notMem center] using same
  · intro x v
    dsimp only [u]
    rw [fderiv_convolution_left_apply _ hc (hk.of_le (by norm_num)) loc]
    exact convolution_indicator_norm_le (ig v) T x
  · intro x v w
    dsimp only [u]
    rw [fderiv_fderiv_convolution_left_apply _ hc hk loc]
    exact convolution_indicator_norm_le (ih v w) T x

end RicciFlow.VolumeDichotomy
