/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomLimit

/-! # Every fixed Euclidean ball is covered by magnified round-slice coordinates -/
noncomputable section
open Metric Set Real DifferentialGeometry DifferentialGeometry.Geometry Manifold
namespace BryantBlueprint.SphericalEnd

private theorem angle_le_half_pi_mul_chord (x y : RoundLink) :
    sphereAngle x y ≤ (π/2) * dist x.val y.val := by
  let a := sphereAngle x y
  have ha : 0 ≤ a := arccos_nonneg _
  have hb : a ≤ π := arccos_le_pi _
  have hs := mul_le_sin (show 0 ≤ a/2 by linarith) (show a/2 ≤ π/2 by linarith)
  have h := mul_le_mul_of_nonneg_left hs pi_pos.le
  rw [roundLink_chord_eq]
  change a ≤ π/2 * (2*sin (a/2))
  calc a = π * (2 / π * (a / 2)) := by field_simp
       _ ≤ _ := by linarith

/-- The inverse radial coordinates cover every Euclidean point of norm less
than the enlarged sphere radius. Its preimage stays at controlled intrinsic
distance, with a bound independent of the time, center and magnification. -/
theorem exists_roundZoomMap_eq_of_norm_lt (t : Iio (0 : ℝ)) {k : ℝ} (hk : 0 < k)
    (o : RoundCylinder) (v : Euc 4) (hv : ‖v‖ < k * sliceRadius t) :
    ∃ x : RoundCylinder, roundZoomMap t k o x = v ∧
      k * roundCylinderLength t o x ≤ (π+1) * ‖v‖ := by
  let r := k * sliceRadius t
  let c := r • o.1.val
  let w := v + c
  have hr : 0 < r := mul_pos hk (sliceRadius_pos t)
  have hc : ‖c‖ = r := by simp [c, norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere]
  have hd : dist w c = ‖v‖ := by simp [w, dist_eq_norm]
  have hb : |‖w‖ - r| ≤ ‖v‖ := by
    simpa only [← hc, ← hd, dist_eq_norm] using abs_norm_sub_norm_le w c
  have hw : 0 < ‖w‖ := by linarith [(abs_le.mp hb).1]
  let y : RoundLink := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm]
    simp [norm_smul, hw.ne']⟩
  have hwy : ‖w‖ • y.val = w := by dsimp [y]; rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  let x : RoundCylinder := (y, o.2 + (‖w‖-r)/k)
  have haxis : k * (x.2-o.2) = ‖w‖-r := by dsimp [x]; field_simp; ring
  have hrad : r + k*(x.2-o.2) = ‖w‖ := by rw [haxis]; ring
  refine ⟨x, ?_, ?_⟩
  · change (r+k*(x.2-o.2)) • y.val - c = v
    rw [hrad,hwy]
    simp [w]
  have hchord : r * dist y.val o.1.val ≤ 2*‖v‖ := by
    calc
      _ = dist (r • y.val) c := by
        rw [show c = r • o.1.val from rfl, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ dist (r • y.val) w + dist w c := dist_triangle _ _ _
      _ ≤ _ := by
        rw [← hwy, dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere,
          Real.norm_eq_abs, mul_one, hwy, hd, abs_sub_comm]
        linarith
  have hθ : r * sphereAngle o.1 y ≤ π*‖v‖ := by
    have hh := mul_le_mul_of_nonneg_left (angle_le_half_pi_mul_chord o.1 y) hr.le
    rw [dist_comm] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left hchord pi_pos.le]
  have hz : |k*(o.2-x.2)| ≤ ‖v‖ := by rwa [← abs_neg, ← mul_neg, neg_sub, haxis]
  have hl : 0 ≤ k * roundCylinderLength t o x := mul_nonneg hk.le ENNReal.toReal_nonneg
  have hangle : 0 ≤ r*sphereAngle o.1 y := mul_nonneg hr.le (arccos_nonneg _)
  have hsq := roundCylinderLength_sq t o x
  have hpy : (k * roundCylinderLength t o x)^2 =
      (r*sphereAngle o.1 y)^2 + |k*(o.2-x.2)|^2 := by
    rw [mul_pow,hsq,sq_abs]
    change _ = (k*sliceRadius t*sphereAngle o.1 y)^2 + _
    ring
  have hsum : k*roundCylinderLength t o x ≤ r*sphereAngle o.1 y + |k*(o.2-x.2)| := by
    nlinarith only [hpy,mul_nonneg hangle (abs_nonneg (k*(o.2-x.2))),hl,hangle,
      abs_nonneg (k*(o.2-x.2))]
  linarith

end BryantBlueprint.SphericalEnd
