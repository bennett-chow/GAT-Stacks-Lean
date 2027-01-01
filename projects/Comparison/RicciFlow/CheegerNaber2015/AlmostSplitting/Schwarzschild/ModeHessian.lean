/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ModeJets

/-! # The actual Hessian of each corrected Schwarzschild scalar mode -/

noncomputable section

open Manifold
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

/-- The nonzero second-covariant-derivative components in the coordinate frame. -/
def modeHess (m c r L A B C : ℝ) (i j : Fin 5) : ℝ :=
  let d := primitiveSlope m r
  match i,j with
  | 0,0 => -(c * (2/3 * (1-m^2/r^2))) + m / (2*r*(r-m))*(A-c*d)
  | 1,1 => m*(r-m)/(2*r^3)*(A-c*d)
  | 2,2 => (-m/2*A - c*(r-m)*d)/L^2
  | 3,3 => (-m/2*A - c*(r-m)*d)*L^2
  | 4,4 => 2*c
  | 0,2 | 2,0 => m/(2*r*L)*B
  | 0,3 | 3,0 => m*L/(2*r)*C
  | _,_ => 0

set_option maxHeartbeats 800000 in
-- Evaluate the 25 components of the covariant Hessian contraction.
theorem second_sub_connection_eq {m r z L : ℝ} (hm : 0 < m) (hr : m < r)
    (hL : 0 < L) (hu : L ^ 2 = 1 - z ^ 2) (c t A B C : ℝ) (i j : Fin 5) :
    secondFormula m c r z L A B C (axis i) j -
        ∑ k, gamma m k i j r z * firstFormula m c r t L A B C k =
      modeHess m c r L A B C i j := by
  have hr₀ := (hm.trans hr).ne'
  have hd := (sub_pos.mpr hr).ne'
  have hL₀ := hL.ne'
  fin_cases i <;> fin_cases j <;>
    norm_num [secondFormula,firstFormula,modeHess,axis_apply,sum_coordinates,gamma,amplitude]
  all_goals try rw [← hu]
  all_goals field_simp [hr₀,hd,hL₀] <;> ring_nf

theorem hessFun_smoothMode {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) (w : regular m)
    (i j : Fin 5) : hessFun (polarMetric hm) (smoothMode hm c a) w (field m i w) (field m j w) =
      modeHess m c (w.val 0) (lat w.val) (sph a w.val) (mer a w.val) (az a w.val) i j := by
  rw [hessFun_coordinate]
  have hd (k : Fin 5) : partialField (smoothMode hm c a) k =
      fun x : regular m => first m c a k x.val := funext (partial_mode hm c a k)
  simp_rw [hd]
  rw [partial_first hm]
  exact second_sub_connection_eq hm w.property.1 (lat_pos w) (lat_sq w) _ _ _ _ _ i j

/-- Contraction in the actual diagonal metric gives zero. -/
theorem trace_modeHess {m r z L : ℝ} (hm : 0 < m) (hr : m < r) (hL : 0 < L)
    (hu : L ^ 2 = 1 - z ^ 2) (c A B C : ℝ) :
    (∑ i, modeHess m c r L A B C i i / diag m i r z) = 0 := by
  have hr₀ := (hm.trans hr).ne'
  have hd := (sub_pos.mpr hr).ne'
  norm_num [sum_coordinates,modeHess,diag,primitiveSlope]
  rw [← hu]
  field_simp [hr₀,hd,hL.ne']
  ring

theorem laplacian_smoothMode {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) (w : regular m) :
    laplacian (LeviCivita (polarMetric hm)) (polarMetric hm) (smoothMode hm c a) w = 0 := by
  rw [laplacian_coordinate]
  simp_rw [hessFun_smoothMode]
  exact trace_modeHess hm w.property.1 (lat_pos w) (lat_sq w) _ _ _ _

end DifferentialGeometry.Schwarzschild.Polar
