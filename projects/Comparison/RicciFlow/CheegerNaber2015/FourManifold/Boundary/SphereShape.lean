/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.CoordinateConnection
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.LevelForm

/-! # Second fundamental form of coordinate spheres from the first metric jet in (8.79) -/

noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem sqrt_flat_inner (x u : E) :
    Real.sqrt ((euclideanMetric (E := E)).inner x u u) = ‖u‖ := by
  change Real.sqrt (inner ℝ u u) = ‖u‖
  rw [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem flat_normGrad_gaussianPotential (x : E) :
    Real.sqrt (normGradSqFun (euclideanMetric (E := E)) gaussianPotential x) = ‖x‖/2 := by
  erw [normGradSqFun,sqrt_flat_inner x (gradFun _ _ x : E),gaussianPotential_gradFun x,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/-- On the fixed collar 1 ≤ |x| ≤ 2, the lower length bound 1/2, upper length bound 2,
and first metric jet bound 1 control the original shape form at every point. -/
theorem abs_coordinate_sphere_secondForm_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (x v w : E) (hx : 1 ≤ ‖x‖) (hx' : ‖x‖ ≤ 2)
    (hlow : ∀ u : E, (1/4:ℝ)*‖u‖^2 ≤ g.inner x u u)
    (hupp : ∀ u : E, g.inner x u u ≤ 4*‖u‖^2)
    (hjet : ‖fderiv ℝ (euclideanMetricCoefficients g) x‖ ≤ 1)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (htan : inner ℝ x w = 0) :
    |levelSecondForm g gaussianPotential x v w| ≤ 104 := by
  let e := euclideanMetric (E := E)
  let f := gaussianPotential (E := E)
  have hvn : ‖v‖ ≤ 2 := by nlinarith [hlow v]
  have hwn : ‖w‖ ≤ 2 := by nlinarith [hlow w]
  have hflat := flat_normGrad_gaussianPotential x
  have hcomp0 (u : E) : g.inner x u u ≤ 4 * e.inner x u u := by
    change g.inner x u u ≤ 4*@inner ℝ E _ u u
    rw [real_inner_self_eq_norm_sq]
    exact hupp u
  have hcomp := inner_gradFun_le_of_metric_lower_bound g e f x 4 (fun u => hcomp0 u)
  change normGradSqFun e f x ≤ 4 * normGradSqFun g f x at hcomp
  have hpos : 0 < normGradSqFun g f x := by
    nlinarith [Real.sq_sqrt (normGradSqFun_nonneg e f x),sq_nonneg (‖x‖-1),
      show Real.sqrt (normGradSqFun e f x) = ‖x‖/2 from hflat]
  have hden : 1/4 ≤ Real.sqrt (normGradSqFun g f x) := by
    have h1 : 1/2 ≤ Real.sqrt (normGradSqFun e f x) := by rw [hflat]; linarith
    have h2 := Real.sqrt_le_sqrt hcomp
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at h2
    linarith
  have heuc (u : E) : Real.sqrt (e.inner x u u) = ‖u‖ := sqrt_flat_inner _ _
  have hb := abs_hessFun_sub_le_of_connectionDifference_bound e g f f.contMDiff x v w 6 (by
    dsimp only
    erw [heuc (PDE.DeTurck.connectionDifference g e x w v : E),heuc v,heuc w]
    have h := norm_connectionDifference_euclidean_le g x v w (by norm_num : (0:ℝ) < 1/4)
      (by norm_num : (0:ℝ) ≤ 1) hlow hjet
    exact h.trans_eq (by ring))
  change |hessFun g f x v w - hessFun e f x v w| ≤
    6 * Real.sqrt (normGradSqFun e f x) * Real.sqrt (e.inner x v v) * Real.sqrt (e.inner x w w)
    at hb
  rw [hflat,heuc,heuc] at hb
  have hprod : ‖v‖*‖w‖ ≤ 2*2 := mul_le_mul hvn hwn (norm_nonneg _) (by norm_num)
  have h1 : |hessFun e f x v w| ≤ 2 := by
    erw [gaussianPotential_hessian x v w]
    change |(1/2:ℝ)*inner ℝ v w| ≤ 2
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [abs_real_inner_le_norm v w]
  have h2 : |hessFun g f x v w| ≤ 26 := by
    have h' : 6*(‖x‖/2)*‖v‖*‖w‖ ≤ 6*(2/2)*2*2 := by gcongr
    linarith [abs_sub_abs_le_abs_sub (hessFun g f x v w) (hessFun e f x v w)]
  have htan' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x w = 0 := by
    rw [← inner_gradFun e f x w]
    change @inner ℝ E _ (gradFun e f x : E) w = 0
    erw [gaussianPotential_gradFun x,real_inner_smul_left,htan,mul_zero]
  rw [levelSecondForm_eq_hessian g f.contMDiff x v w hpos htan',abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
  linarith

end DifferentialGeometry.FourManifold
