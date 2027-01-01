/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.BallOscillation
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lower bounds on an actual ball from a logarithmic gradient estimate

For a positive function strictly below a fixed upper value, the square root
of its logarithmic deficit has an exact intrinsic gradient formula. A local
gradient estimate therefore propagates a pointwise lower bound across an
actual Riemannian ball. Only local `C¹` regularity is used.

No compactness, connectedness, completeness, boundary assumption, or
positive-dimensional assumption is needed. The strict upper margin avoids
the nondifferentiability of square root at zero.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact squared gradient of the square root of a positive logarithmic
deficit. Differentiability and the strict margin are needed only at `x`. -/
theorem normGradSqFun_sqrt_log_div
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M} {U : ℝ}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hpos : 0 < u x) (hupper : u x < U) :
    normGradSqFun g (fun y => Real.sqrt (Real.log (U / u y))) x =
      normGradSqFun g u x / (4 * (u x) ^ 2 * Real.log (U / u x)) := by
  have hU : 0 < U := hpos.trans hupper
  have hratio : 0 < U / u x := div_pos hU hpos
  have hlog : 0 < Real.log (U / u x) :=
    Real.log_pos ((one_lt_div hpos).mpr hupper)
  have hroot : 0 < Real.sqrt (Real.log (U / u x)) := Real.sqrt_pos.mpr hlog
  have hquot : HasDerivAt (fun r : ℝ => U / r) (-U / (u x) ^ 2) (u x) := by
    simpa only [id_eq, Pi.div_apply, zero_mul, mul_one, zero_sub] using!
      (hasDerivAt_const (u x) U).div (hasDerivAt_id (u x)) hpos.ne'
  have hd : HasDerivAt (fun r : ℝ => Real.sqrt (Real.log (U / r)))
      (-1 / (2 * u x * Real.sqrt (Real.log (U / u x)))) (u x) := by
    convert (hquot.log hratio.ne').sqrt hlog.ne' using 1
    field_simp [hU.ne', hpos.ne', hroot.ne']
  change g.inner x (gradientFun g (fun y => Real.sqrt (Real.log (U / u y))) x)
      (gradientFun g (fun y => Real.sqrt (Real.log (U / u y))) x) = _
  rw [gradientFun_comp g hd.differentiableAt hu, hd.deriv]
  simp only [map_smul, smul_apply, smul_eq_mul]
  calc
    _ = normGradSqFun g u x /
        (4 * (u x) ^ 2 * Real.sqrt (Real.log (U / u x)) ^ 2) := by
      change _ = g.inner x (gradientFun g u x) (gradientFun g u x) / _
      field_simp [hpos.ne', hroot.ne']
      ring
    _ = _ := by rw [Real.sq_sqrt hlog.le]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A local logarithmic gradient-square bound propagates a lower bound from
the center throughout the same actual ball. The upper value is positive
because the center's value is positive and strictly below it. -/
theorem lower_bound_of_logarithmic_gradient_sq_le_on_ball
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {o y : M} {R U : ℝ} {L : ℝ≥0}
    (hR : 0 < R) (hu : ContMDiffOn I 𝓘(ℝ) 1 u (riemannianBallOf g o R))
    (hpos : ∀ z ∈ riemannianBallOf g o R, 0 < u z)
    (hupper : ∀ z ∈ riemannianBallOf g o R, u z < U)
    (hgrad : ∀ z ∈ riemannianBallOf g o R,
      normGradSqFun g u z ≤ 4 * (L : ℝ) ^ 2 * (u z) ^ 2 * Real.log (U / u z))
    (hy : y ∈ riemannianBallOf g o R) :
    U * Real.exp (-(Real.sqrt (Real.log (U / u o)) + 2 * (L : ℝ) * R) ^ 2) ≤ u y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hopen : IsOpen (riemannianBallOf g o R) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨δ, hδ, hzδ⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hz
    have hlocal := eventually_riemannianEDist_lt I z
      (c := (δ : ℝ≥0∞)) (by exact_mod_cast hδ)
    filter_upwards [hlocal] with w hw
    exact (riemannianEDistOf_triangle g o z w).trans_lt
      ((add_le_add_right hw.le _).trans_lt hzδ)
  have ho : o ∈ riemannianBallOf g o R := by
    change riemannianEDistOf g o o < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hU : 0 < U := (hpos o ho).trans (hupper o ho)
  have hlog (z : M) (hz : z ∈ riemannianBallOf g o R) : 0 < Real.log (U / u z) :=
    Real.log_pos ((one_lt_div (hpos z hz)).mpr (hupper z hz))
  have hudiff (z : M) (hz : z ∈ riemannianBallOf g o R) :
      MDifferentiableAt I 𝓘(ℝ) u z :=
    ((hu z hz).contMDiffAt (hopen.mem_nhds hz)).mdifferentiableAt one_ne_zero
  let v : M → ℝ := fun z => Real.sqrt (Real.log (U / u z))
  have hv : ContMDiffOn I 𝓘(ℝ) 1 v (riemannianBallOf g o R) := by
    intro z hz
    have hprofile : ContDiffAt ℝ 1 (fun r : ℝ => Real.sqrt (Real.log (U / r))) (u z) :=
      (((contDiffAt_const.div contDiffAt_id (hpos z hz).ne').log
        (div_pos hU (hpos z hz)).ne').sqrt (hlog z hz).ne')
    exact hprofile.comp_contMDiffWithinAt (hu z hz)
  have hvgrad (z : M) (hz : z ∈ riemannianBallOf g o R) :
      g.inner z (gradientFun g v z) (gradientFun g v z) ≤ (L : ℝ) ^ 2 := by
    change normGradSqFun g (fun w => Real.sqrt (Real.log (U / u w))) z ≤ (L : ℝ) ^ 2
    rw [normGradSqFun_sqrt_log_div g (hudiff z hz) (hpos z hz) (hupper z hz)]
    apply (div_le_iff₀ (show 0 < 4 * (u z) ^ 2 * Real.log (U / u z) by
      exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hpos z hz))) (hlog z hz))).mpr
    calc
      _ ≤ 4 * (L : ℝ) ^ 2 * (u z) ^ 2 * Real.log (U / u z) := hgrad z hz
      _ = _ := by ring
  have hosc := abs_sub_le_two_mul_of_gradient_sq_le_on_ball g hv hvgrad hy ho
  have hvbound : v y ≤ v o + 2 * (L : ℝ) * R := by
    linarith only [(le_abs_self _).trans hosc]
  have hsquare : (v y) ^ 2 ≤ (v o + 2 * (L : ℝ) * R) ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by dsimp [v]; positivity)).mpr hvbound
  have hlogbound : Real.log (U / u y) ≤ (v o + 2 * (L : ℝ) * R) ^ 2 := by
    simpa only [v, Real.sq_sqrt (hlog y hy).le] using hsquare
  calc
    U * Real.exp (-(Real.sqrt (Real.log (U / u o)) + 2 * (L : ℝ) * R) ^ 2) ≤
        U * Real.exp (-Real.log (U / u y)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlogbound)) hU.le
    _ = u y := by
      rw [Real.exp_neg, Real.exp_log (div_pos hU (hpos y hy))]
      field_simp

end DifferentialGeometry.Geometry.Operator
