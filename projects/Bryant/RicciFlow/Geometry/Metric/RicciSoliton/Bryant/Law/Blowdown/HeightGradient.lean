/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.HeightEvolution

/-! # The canonical gradient in normalized height coordinates

The differential of the moving chart sends the Euclidean Euler field to
`√r (1−scal)⁻¹ grad f`. Regularity of the original normal chart forces the
denominator to be nonzero on its entire source.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

theorem chart_one_sub_scalar_ne_zero (C : NormalEndChart g f) {x : Euc 4}
    (hx : x ∈ C.chart.source) : 1 - metricScalarAt g (C.chart x) ≠ 0 := by
  intro h
  let n := radialDirection x
  have hnorm : ‖n‖ = 1 := norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
  have hz : mfderiv I₄ I₄ C.chart x n = 0 := by
    rw [show mfderiv I₄ I₄ C.chart x n = _ from C.normal x hx, h, inv_zero, zero_smul]
  have hi := C.gradient_chart hx n
  change g.inner (C.chart x) (gradFun g f (C.chart x)) (mfderiv I₄ I₄ C.chart x n) = ⟪n,n⟫_ℝ at hi
  rw [hz, map_zero, real_inner_self_eq_norm_sq, hnorm] at hi
  norm_num at hi

theorem logPolarMap_euler (r t : ℝ) {y : Euc 4} (hy : 0 < ‖y‖) :
    fderiv ℝ (logPolarMap r t) y y = Real.sqrt r • radialDirection y := by
  let n := radialDirection y
  have hn : ‖n‖ = 1 := norm_radialDirection hy
  have he : ‖y‖ • n = y := NormalEndChart.norm_smul_radialDirection hy
  have hi : ⟪n,y⟫_ℝ = ‖y‖ := by
    conv_lhs => rw [← he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have ha : NormalEndChart.angularPart n y = 0 := by
    rw [NormalEndChart.angularPart, hi, he, sub_self]
  rw [logPolarMap_derivative r t hy]
  change _ • NormalEndChart.angularPart n y + (Real.sqrt r / ‖y‖ * ⟪n,y⟫_ℝ) • n = _
  rw [ha, smul_zero, zero_add, hi, div_mul_cancel₀ _ hy.ne']

set_option backward.isDefEq.respectTransparency false in
theorem normalMovingMap_euler (C : NormalEndChart g f) {r t : ℝ} {y : Euc 4}
    (hy : 0 < ‖y‖) (hs : C.start < movingHeight r t (Real.log ‖y‖)) :
    mfderiv I₄ I₄ (normalMovingMap C r t) y y =
      (Real.sqrt r * (1 - metricScalarAt g (normalMovingMap C r t y))⁻¹) •
        gradFun g f (normalMovingMap C r t y) := by
  let q := logPolarMap r t y
  let n := radialDirection y
  have hn : ‖n‖ = 1 := norm_radialDirection hy
  have hq : q ∈ C.chart.source := by
    rw [show q = _ from logPolarMap_eq r t y]
    exact C.ray_mem hs hn
  have he : ‖q‖⁻¹ • q = n := by
    change NormalEndChart.radialDirection q = n
    rw [show q = _ from logPolarMap_eq r t y, NormalEndChart.radialDirection_ray
      (C.start_pos.trans hs) hn]
  have hd := (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hq)).mdifferentiableAt
    (by simp)
  have hl := (logPolarMap_contDiffAt r t (norm_pos_iff.mp hy)).contMDiffAt.mdifferentiableAt
    (by simp)
  change mfderiv I₄ I₄ ((C.chart : Euc 4 → M) ∘ logPolarMap r t) y y = _
  rw [mfderiv_comp y hd hl]
  change mfderiv I₄ I₄ C.chart q (mfderiv I₄ I₄ (logPolarMap r t) y y) = _
  rw [mfderiv_eq_fderiv]
  change mfderiv I₄ I₄ C.chart q (fderiv ℝ (logPolarMap r t) y y) = _
  rw [logPolarMap_euler r t hy]
  have hdir : mfderiv I₄ I₄ C.chart q n =
      (1 - metricScalarAt g (C.chart q))⁻¹ • gradFun g f (C.chart q) := by
    rw [← he]
    exact C.normal q hq
  change mfderiv I₄ I₄ C.chart q (Real.sqrt r • n) = _
  have hh := (mfderiv I₄ I₄ C.chart q).map_smul (Real.sqrt r) n
  rw [hh, hdir, smul_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The corrected clock vector, pushed forward by the actual coordinate map,
is the canonical gradient of the rescaled steady soliton. -/
theorem normalMovingMap_clock_generator (C : NormalEndChart g f) {r t : ℝ} (hr : 0 < r)
    {y : Euc 4} (hy : 0 < ‖y‖) (hs : C.start < movingHeight r t (Real.log ‖y‖)) :
    let z := normalMovingMap C r t y
    mfderiv I₄ I₄ (normalMovingMap C r t) y
      ((1 - metricScalarAt g z) • normalClockVector r y) =
      gradFun (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (-f) z := by
  let z := normalMovingMap C r t y
  have hd := normalMovingMap_euler C hy hs
  have hc : logPolarMap r t y ∈ C.chart.source := by
    rw [logPolarMap_eq]
    exact C.ray_mem hs (norm_radialDirection hy)
  have hn : 1 - metricScalarAt g z ≠ 0 := chart_one_sub_scalar_ne_zero C hc
  let d := mfderiv I₄ I₄ (normalMovingMap C r t) y
  change d ((1 - metricScalarAt g z) • (-Real.sqrt r • (y : TangentSpace I₄ y))) = _
  rw [map_smul, map_smul, show d y = _ from hd]
  have hgrad : gradFun (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (-f) z =
      (r⁻¹)⁻¹ • gradFun g (-f) z := gradientFun_scale _ _ _ _ _
  have hn' : gradFun g (-f) z = -gradFun g f z :=
    Connection.gradFun_neg g (f.contMDiff.mdifferentiableAt (by simp))
  rw [hgrad, inv_inv, hn', smul_smul, smul_smul, smul_neg, ← neg_smul]
  change _ • gradFun g f z = -r • gradFun g f z
  congr 1
  change (1 - metricScalarAt g z) * (-Real.sqrt r) * (Real.sqrt r * (1 - metricScalarAt g z)⁻¹) = -r
  field_simp [hn]
  nlinarith [Real.sq_sqrt hr.le]

end BryantLaw
