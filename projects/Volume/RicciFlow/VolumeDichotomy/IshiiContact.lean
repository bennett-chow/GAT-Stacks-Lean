/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Viscosity.SupConvolution
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Minimum

/-! # Curvature of an upper test of the quadratic sup-convolution -/
noncomputable section

open Set Filter DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Convex
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At a maximizing point of the regularization, the touching test lies
above the corresponding translated paraboloid. -/
theorem supConvolutionOn_upper_test_hessian_lower
    {s : Set F} {u φ : F → ℝ} (hu : BddAbove (u '' s)) {ε : ℝ} (hε : 0 < ε)
    {x y : F} (hy : y ∈ s) (hmax : supConvolutionOn s u ε x = u y - dist x y ^ 2 / (2 * ε))
    (hφ : ContDiff ℝ 2 φ) (hm : IsLocalMax (fun z => supConvolutionOn s u ε z - φ z) x)
    (v : F) : -ε⁻¹ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  let q (z : F) := (2 * ε)⁻¹ * ‖z - y‖ ^ 2
  have hq (z : F) : q z = dist z y ^ 2 / (2 * ε) := by
    rw [dist_eq_norm, div_eq_mul_inv, mul_comm]
  have hmin : IsLocalMin (fun z => φ z + q z) x := by
    obtain ⟨M, hM⟩ := hu
    filter_upwards [hm] with z hz
    have hbd : BddAbove ((fun w => u w - dist z w ^ 2 / (2 * ε)) '' s) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact (sub_le_self _ (by positivity)).trans (hM (mem_image_of_mem _ hw))
    have h := le_csSup hbd (mem_image_of_mem (fun w => u w - dist z w ^ 2 / (2 * ε)) hy)
    change u y - dist z y ^ 2 / (2 * ε) ≤ supConvolutionOn s u ε z at h
    change supConvolutionOn s u ε z - φ z ≤ supConvolutionOn s u ε x - φ x at hz
    change φ x + q x ≤ φ z + q z
    rw [hq, hq]
    linarith only [hz, hmax, h]
  have hdq (z : F) : HasFDerivAt q (ε⁻¹ • innerSL ℝ (z - y)) z := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const y).norm_sq.const_mul ((2 * ε)⁻¹)
    have hs : (2 * ε)⁻¹ * 2 = ε⁻¹ := by simp [mul_inv_rev]
    simpa only [q, Function.comp_def, id_eq, ContinuousLinearMap.comp_id, two_nsmul,
      ← two_smul ℝ, smul_smul, hs] using h
  have hD (z : F) : fderiv ℝ (fun z => φ z + q z) z =
      fderiv ℝ φ z + ε⁻¹ • innerSL ℝ (z - y) :=
    (((hφ.differentiable (by norm_num) z).hasFDerivAt).add (hdq z)).fderiv
  have hreg : ContDiff ℝ 2 (fun z => φ z + q z) :=
    hφ.add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have h := secondDirectional_nonneg_of_localMin hreg.contDiffAt hmin v
  simp_rw [hD, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at h
  have hdφ := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
    ).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  let L := innerSL ℝ v
  have hlin : HasFDerivAt (fun z : F => ε⁻¹ * inner ℝ (z - y) v) (ε⁻¹ • L) x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, L, innerSL_apply_apply,
      real_inner_comm v] using
      ((L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)).const_mul ε⁻¹)
  have heq : fderiv ℝ (fun q => fderiv ℝ φ q v + ε⁻¹ * inner ℝ (q - y) v) x = _ :=
    (hdφ.add hlin).fderiv
  rw [heq] at h
  simp only [ContinuousLinearMap.comp_zero, zero_add, add_apply, ContinuousLinearMap.flip_apply,
    smul_apply, smul_eq_mul, L, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
  linarith only [h]

end RicciFlow.VolumeDichotomy
