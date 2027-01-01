/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.WarpedProduct.RealFiber
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Operator.Cylinder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Rapidly changing sectional curvature on a warped torus cover

The coordinates on the cover are `((z, x), y)`. For integral frequencies the
metric is periodic in each coordinate, and the book descends it to the torus.
-/

noncomputable section

open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.OscillatingTorus

/-- Length of the coordinate vector in the fiber direction. -/
def warp (m x : ℝ) : ℝ := 1 + Real.cos (m * x) / m ^ 2

private theorem warp_smooth (m : ℝ) : ContDiff ℝ ∞ (warp m) := by
  unfold warp
  fun_prop

theorem warp_pos {m : ℝ} (hm : 2 ≤ m) (x : ℝ) : 0 < warp m x := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos (by linarith)
  have hn : 0 < m ^ 2 + Real.cos (m * x) := by
    nlinarith [Real.neg_one_le_cos (m * x), sq_nonneg (m - 2)]
  have h := div_pos hn hm2
  simpa [add_div, ne_of_gt hm2, warp] using h
-- End of warp_pos

private theorem warp_first {m : ℝ} (hm : 2 ≤ m) (x : ℝ) :
    HasDerivAt (warp m) (-Real.sin (m * x) / m) x := by
  have hm0 : m ≠ 0 := by linarith
  have h := (((Real.hasDerivAt_cos (m * x)).comp x
    ((hasDerivAt_id x).const_mul m)).div_const (m ^ 2)).const_add 1
  change HasDerivAt (warp m) (-(Real.sin (m * x)) * (m * 1) / m ^ 2) x at h
  convert h using 1
  field_simp [hm0]

private theorem warp_second {m : ℝ} (hm : 2 ≤ m) (x : ℝ) :
    deriv (deriv (warp m)) x = -Real.cos (m * x) := by
  have hm0 : m ≠ 0 := by linarith
  rw [show deriv (warp m) = fun y => -Real.sin (m * y) / m from
    funext (fun y => (warp_first hm y).deriv)]
  have h := (((Real.hasDerivAt_sin (m * x)).comp x
    ((hasDerivAt_id x).const_mul m)).neg.div_const m).deriv
  change deriv (fun y => -Real.sin (m * y) / m) x =
      -(Real.cos (m * x) * (m * 1)) / m at h
  rw [h]
  field_simp [hm0]

/-- The local metric `dz² + dx² + warp(m,x)² dy²` on the covering space. -/
def coverMetric (m : ℝ) (hm : 2 ≤ m) :
    SmoothRiemannianMetric ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ) :=
  (cylinderMetric (euclideanMetric (E := ℝ))).warpedProduct
    (euclideanMetric (E := ℝ)) (fun p : ℝ × ℝ => warp m p.2)
    ((warp_smooth m).contMDiff.comp contMDiff_snd) (fun p => warp_pos hm p.2)

private theorem coverMetric_inner {m : ℝ} (hm : 2 ≤ m) (p : (ℝ × ℝ) × ℝ)
    (v w : TangentSpace ((𝓘(ℝ).prod 𝓘(ℝ)).prod 𝓘(ℝ)) p) :
    (coverMetric m hm).inner p v w =
      v.1.1 * w.1.1 + v.1.2 * w.1.2 + warp m p.1.2 ^ 2 * (v.2 * w.2) := by
  unfold coverMetric
  rw [SmoothRiemannianMetric.warpedProduct_inner (cylinderMetric (euclideanMetric (E := ℝ)))
    (euclideanMetric (E := ℝ)) (fun q : ℝ × ℝ => warp m q.2)
    ((warp_smooth m).contMDiff.comp contMDiff_snd) (fun q => warp_pos hm q.2) p v w,
    cylinderMetric_inner (euclideanMetric (E := ℝ)) p.1 v.1 w.1,
    euclideanMetric_inner p.1.1 v.1.1 w.1.1, euclideanMetric_inner p.2 v.2 w.2]
  change w.1.1 * v.1.1 + v.1.2 * w.1.2 + warp m p.1.2 ^ 2 * (w.2 * v.2) = _
  ring

/-- The actual sectional curvature of the plane containing the varying base
and fiber directions of the covering metric. -/
theorem sectionalCurvature_xy {m : ℝ} (hm : 2 ≤ m) (z x y : ℝ) :
    sectionalCurvature (coverMetric m hm) ((z, x), y) ((0, 1), 0) ((0, 0), 1) =
      Real.cos (m * x) / warp m x := by
  change sectionalCurvature (coverMetric m hm) ((z, x), y)
    ((0, 1), 0) (0, 1) = _
  rw [sectionalCurvature_eq_metricRm04StandardAt_div (coverMetric m hm) ((z, x), y)
    ((0, 1), 0) (0, 1),
    coverMetric_inner hm _ ((0, 1), 0) ((0, 1), 0),
    coverMetric_inner hm _ (0, 1) (0, 1), coverMetric_inner hm _ ((0, 1), 0) (0, 1),
    coverMetric,
    metricRm04StandardAt_warpedProduct_real_mixed
      (cylinderMetric (euclideanMetric (E := ℝ))) (fun p : ℝ × ℝ => warp m p.2)
      ((warp_smooth m).contMDiff.comp contMDiff_snd) (fun p => warp_pos hm p.2)
      (z, x) y (0, 1),
    hessFun_comp_height_cylinderMetric (euclideanMetric (E := ℝ)) (warp_smooth m)
      (z, x) (0, 1) (0, 1)]
  simp [warp_second hm]
  field_simp [(warp_pos hm x).ne']
-- End of sectionalCurvature_xy

/-- At phase π/2 the sectional curvature in the xy-plane has derivative
`-m` along the unit x-direction. -/
theorem hasDerivAt_sectionalCurvature_mark {m : ℝ} (hm : 2 ≤ m) :
    HasDerivAt (fun x : ℝ => sectionalCurvature (coverMetric m hm)
      ((0, x), 0) ((0, 1), 0) ((0, 0), 1)) (-m) (Real.pi / (2 * m)) := by
  simp only [sectionalCurvature_xy hm]
  let b := Real.pi / (2 * m)
  have hb : m * b = Real.pi / 2 := by
    dsimp [b]
    field_simp [show m ≠ 0 by linarith]
  have hw : warp m b = 1 := by
    simp [warp, hb]
  have h := ((Real.hasDerivAt_cos (m * b)).comp b
    ((hasDerivAt_id b).const_mul m)).div (warp_first hm b) (warp_pos hm b).ne'
  change HasDerivAt (fun x : ℝ => Real.cos (m * x) / warp m x)
    ((-Real.sin (m * b) * (m * 1) * warp m b -
      Real.cos (m * b) * (-Real.sin (m * b) / m)) / warp m b ^ 2) b at h
  simpa [hb, hw] using h
-- End of hasDerivAt_sectionalCurvature_mark

end RicciFlow.Geometry.OscillatingTorus
