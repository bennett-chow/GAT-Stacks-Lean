/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarCoordinateFields

/-! # The Christoffel symbols of the native smooth polar metric -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

theorem polarMetric_inner_field_right {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates)
    (k : Fin 5) : (polarMetric hm).inner w v (field m k w) =
      diag m k (w.val 0) (w.val 2) * v k := by
  rw [field_apply,polarMetric_inner]
  simp [axis_apply,mul_ite]

theorem polarMetric_inner_fields {m : ℝ} (hm : 0 < m) (w : regular m) (i j : Fin 5) :
    (polarMetric hm).inner w (field m i w) (field m j w) =
      if j = i then liftField (diag m j) w.val else 0 := by
  erw [polarMetric_inner_field_right hm w (field m i w) j]
  rw [field_apply]
  simp [liftField,axis_apply,mul_ite,eq_comm]

theorem dir_inner_fields {m : ℝ} (hm : 0 < m) (w : regular m) (i j k : Fin 5) :
    directionalDerivAlong (I := 𝓘(ℝ,Coordinates)) (field m i)
      (fun y => (polarMetric hm).inner y (field m j y) (field m k y)) w =
      if k = j then coordDeriv i (diag m k) (w.val 0) (w.val 2) else 0 := by
  simp_rw [polarMetric_inner_fields]
  by_cases h : k = j
  · simp only [h,ite_true,directionalDerivAlong,field_apply]
    exact mvfderiv_liftField _ w (((contDiffOn_lift_diag hm j).contDiffAt
      ((regular m).isOpen.mem_nhds w.property)).differentiableAt (by simp)) i
  rw [show (fun y : regular m => if k = j then liftField (diag m k) y.val else 0) =
    (fun _ => 0) from funext (fun _ => ite_eq_right h)]
  simp [h,directionalDerivAlong,mvfderiv_const]; rfl

/-- The actual Levi-Civita covariant derivative of the original coordinate
fields, extracted as the specified coordinate of the native tangent vector. -/
theorem leviCivita_field_coord {m : ℝ} (hm : 0 < m) (w : regular m) (i j k : Fin 5) :
    (show Coordinates from (LeviCivita (polarMetric hm) (field m j) w) (field m i w)) k =
      gamma m k i j (w.val 0) (w.val 2) := by
  have h := leviCivitaConnectionOfMetric_inner_eq_koszulScalar (polarMetric hm)
    (field m i) (field m j) (field m k) w ((contMDiff_field m i).mdifferentiableAt (by simp))
    ((contMDiff_field m j).mdifferentiableAt (by simp))
    ((contMDiff_field m k).mdifferentiableAt (by simp))
  erw [polarMetric_inner_field_right hm w _ k] at h
  simp only [koszulScalar,dir_inner_fields hm w,bracket_field,map_zero,add_zero,sub_zero] at h
  have hr : m < w.val 0 := w.property.1
  have hz : 0 < 1 - w.val 2 ^ 2 := w.property.2
  erw [gamma_eq_metricChristoffel hm hr hz k i j,metricChristoffel]
  have hd := diag_pos hm hr hz k
  apply (eq_div_iff (mul_pos (by norm_num) hd).ne').mpr
  convert congrArg (fun a : ℝ => 2 * a) h using 1
  · unfold LeviCivita; ring
  · by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [*, eq_comm]

theorem contDiffOn_lift_gamma {m : ℝ} (hm : 0 < m) (k i j : Fin 5) :
    ContDiffOn ℝ ∞ (liftField (gamma m k i j)) (regular m) := by
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  have h₁ : 0 < w 0 - m := sub_pos.mpr hw.1
  have h₂ : 0 < w 0 := hm.trans hw.1
  have h₃ : 0 < 1 - w 2 ^ 2 := hw.2
  have hR : ContDiffAt ℝ ∞ (fun z : Coordinates => z 0) w := (coordinate 0).contDiff.contDiffAt
  have hZ : ContDiffAt ℝ ∞ (fun z : Coordinates => z 2) w := (coordinate 2).contDiff.contDiffAt
  unfold liftField
  fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp [gamma] <;> fun_prop (disch := positivity)

end DifferentialGeometry.Schwarzschild.Polar
