/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarGramModel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.AngularBounds

/-! # Uniform height and Jacobian bounds on a fixed Euclidean shell -/

noncomputable section
open Set Filter Metric Topology
open scoped InnerProductSpace
open BryantBlueprint
namespace BryantLaw

/-- The exterior chart height on a fixed neighborhood of the unit sphere is comparable
to the base potential. The spatial Jacobian costs at most one power of that potential. -/
theorem zeroTime_polar_shell {R : ℝ} (hR : 16 ≤ R) {y : Cart} (hy : |‖y‖ - 1| < 1 / 2) :
    let s := movingHeight R 0 (Real.log ‖y‖)
    y ≠ 0 ∧ R/2 ≤ s ∧ s ≤ 2*R ∧ ‖logPolarMap R 0 y‖ = s ∧
      ‖fderiv ℝ (logPolarMap R 0) y‖ ≤ 10*R := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
  have hp : 0 < ‖y‖ := by linarith only [h₁]
  have hr : 0 ≤ R := by linarith only [hR]
  have hInv : (‖y‖)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by linarith only [h₁])
  have hL : -2 ≤ Real.log ‖y‖ := by linarith only [Real.one_sub_inv_le_log_of_pos hp,hInv]
  have hU : Real.log ‖y‖ ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos hp,h₂]
  have hsq := Real.sq_sqrt hr
  have hs₄ : 4 ≤ √R := by nlinarith only [hsq,hR,Real.sqrt_nonneg R]
  have hhalf : 2*√R ≤ R/2 := by
    nlinarith only [hsq,mul_nonneg (Real.sqrt_nonneg R) (sub_nonneg.mpr hs₄)]
  let s := movingHeight R 0 (Real.log ‖y‖)
  have hl : R/2 ≤ s := by
    dsimp [s,movingHeight]
    nlinarith only [mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg R),hhalf]
  have hu : s ≤ 2*R := by
    dsimp [s,movingHeight]
    nlinarith only [mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg R),hhalf,hr]
  have hs : 0 ≤ s := by linarith only [hr,hl]
  let n := radialDirection y
  have hn : ‖n‖ = 1 := NormalEndChart.norm_radialDirection hp
  refine ⟨norm_pos_iff.mp hp,hl,hu,?_,?_⟩
  · rw [logPolarMap_eq,norm_smul,Real.norm_of_nonneg hs,hn,mul_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [logPolarMap_derivative R 0 hp]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (div_nonneg hs hp.le),Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg R) hp.le),hn,mul_one]
  have hDot := abs_real_inner_le_norm n v
  rw [hn,one_mul] at hDot
  have hv := NormalEndChart.norm_angularPart_le n v hn
  have hsr : s/‖y‖ ≤ 4*R := by
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul hu hInv (inv_nonneg.mpr hp.le) (by positivity : 0 ≤ 2*R)]
  have hsqrt : √R/‖y‖ ≤ 2*R := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul (show √R ≤ R by linarith only [hhalf,hr]) hInv
      (inv_nonneg.mpr hp.le) hr
    linarith only [h]
  nlinarith only [mul_le_mul hsr hv (norm_nonneg _) (by positivity : 0 ≤ 4*R),
    mul_le_mul hsqrt hDot (abs_nonneg _) (by positivity : 0 ≤ 2*R)]

end BryantLaw
