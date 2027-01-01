/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundPlacement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Transport estimates for arbitrary pairs after recovering a relative round marking -/
noncomputable section
open Set Filter MeasureTheory Asymptotics Topology
open DifferentialGeometry
open scoped Topology Asymptotics RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

private theorem angle_eq_vecAngle (x y : RoundLink) :
    sphereAngle x y = InnerProductGeometry.angle (x : Euc 4) (y : Euc 4) := by
  simp [sphereAngle, InnerProductGeometry.angle, norm_eq_of_mem_sphere]

/-- The angular distance to a fixed point is globally Lipschitz in ambient
chord distance, including at both poles of the spherical distance function. -/
theorem abs_sphereAngle_sub_le_chord (x y z : RoundLink) :
    |sphereAngle x y - sphereAngle x z| ≤ (Real.pi / 2) * dist (y : Euc 4) (z : Euc 4) := by
  have hp (v w : RoundLink) : sphereAngle v w ≤
      (Real.pi / 2) * dist (v : Euc 4) (w : Euc 4) := by
    rw [roundLink_chord_eq]
    have hn : 0 ≤ sphereAngle v w / 2 := div_nonneg (Real.arccos_nonneg _) (by norm_num)
    have hu : sphereAngle v w / 2 ≤ Real.pi / 2 := by
      exact div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)
    have h := Real.mul_le_sin hn hu
    have he := mul_le_mul_of_nonneg_left h Real.pi_pos.le
    field_simp [Real.pi_ne_zero] at he
    linarith
  apply abs_le.mpr
  have h₁ := InnerProductGeometry.angle_le_angle_add_angle (x : Euc 4) y z
  have h₂ := InnerProductGeometry.angle_le_angle_add_angle (x : Euc 4) z y
  rw [InnerProductGeometry.angle_comm (z : Euc 4) y] at h₂
  simp only [← angle_eq_vecAngle] at h₁ h₂
  constructor <;> linarith only [hp y z, h₁, h₂]

private theorem length_eq_complexNorm (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    roundCylinderLength t x y = ‖(⟨sliceRadius t * sphereAngle x.1 y.1, x.2 - y.2⟩ : ℂ)‖ := by
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
  change roundCylinderLength t x y ^ 2 = _
  rw [roundCylinderLength_sq, Complex.sq_norm, Complex.normSq_apply]
  dsimp only
  ring

/-- A bound in the model radius, angular end point and axial end point; the
same axial origin is used for every target in this estimate. -/
theorem abs_roundCylinderLength_sub_of_placements (s t : Iio (0 : ℝ))
    (x y z : RoundLink) (a b c : ℝ) :
    |roundCylinderLength s (x, a) (y, b) - roundCylinderLength t (x, a) (z, c)| ≤
      Real.pi * |sliceRadius s - sliceRadius t| +
      (sliceRadius t * (Real.pi / 2)) * dist (y : Euc 4) (z : Euc 4) + |b - c| := by
  let U : ℂ := ⟨sliceRadius s * sphereAngle x y, a - b⟩
  let V : ℂ := ⟨sliceRadius t * sphereAngle x z, a - c⟩
  have h₁ := (abs_norm_sub_norm_le U V).trans (Complex.norm_le_abs_re_add_abs_im (U - V))
  rw [length_eq_complexNorm, length_eq_complexNorm]
  refine h₁.trans ?_
  change |sliceRadius s * sphereAngle x y - sliceRadius t * sphereAngle x z| +
    |(a - b) - (a - c)| ≤ _
  have hab : |(a - b) - (a - c)| = |b - c| := by rw [show (a - b) - (a - c) = c - b by ring,
    abs_sub_comm]
  rw [hab]
  apply add_le_add_left
  rw [show sliceRadius s * sphereAngle x y - sliceRadius t * sphereAngle x z =
    (sliceRadius s - sliceRadius t) * sphereAngle x y +
    sliceRadius t * (sphereAngle x y - sphereAngle x z) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ sphereAngle x y from Real.arccos_nonneg _),
    abs_of_pos (sliceRadius_pos t), mul_comm Real.pi]
  have h₂ := mul_le_mul_of_nonneg_left (Real.arccos_le_pi
    ⟪(x : Euc 4), (y : Euc 4)⟫) (abs_nonneg (sliceRadius s - sliceRadius t))
  have h₃ := mul_le_mul_of_nonneg_left (abs_sphereAngle_sub_le_chord x y z) (sliceRadius_pos t).le
  dsimp only [sphereAngle] at *
  linarith only [h₂, h₃]

/-- Simultaneous marking control gives linear displacement of each cross-chart
pair distance. The endpoints need not be fixed in advance of the good time. -/
theorem linear_roundCylinderLength_displacement (t : ℝ → Iio (0 : ℝ)) (x y : RoundLink)
    (A : ℝ → Euc 4 →L[ℝ] Euc 4) (w : ℝ → RoundLink) (hw : ∀ s, (w s : Euc 4) = A s y)
    (a : ℝ) (z : ℝ → ℝ) {S : Set ℝ} {T : ℝ}
    (ht : DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T)
    (hz : DifferentiableWithinAt ℝ z S T)
    (hA : (fun s => A s - A T) =O[𝓝[S] T] (fun s => s - T)) :
    (fun s => roundCylinderLength (t s) (x, a) (w s, z s) -
      roundCylinderLength (t T) (x, a) (w T, z T)) =O[𝓝[S] T] (fun s => s - T) := by
  have hR : DifferentiableWithinAt ℝ (fun s => sliceRadius (t s)) S T :=
    (ht.const_mul (-4)).sqrt (by nlinarith [show (t T : ℝ) < 0 from (t T).2])
  obtain ⟨K₁,h₁⟩ := hR.isBigO_sub.bound
  obtain ⟨K₂,h₂⟩ := hA.bound
  obtain ⟨K₃,h₃⟩ := hz.isBigO_sub.bound
  apply IsBigO.of_bound (Real.pi * K₁ + sliceRadius (t T) * (Real.pi / 2) * K₂ + K₃)
  filter_upwards [h₁, h₂, h₃] with s hs ha hz'
  have hL := abs_roundCylinderLength_sub_of_placements (t s) (t T) x (w s) (w T) a (z s) (z T)
  have hW : dist (w s : Euc 4) (w T : Euc 4) ≤ ‖A s - A T‖ := by
    rw [hw, hw, dist_eq_norm]
    simpa only [sub_apply, norm_eq_of_mem_sphere y, mul_one] using
      (A s - A T).le_opNorm (y : Euc 4)
  simp only [Real.norm_eq_abs] at *
  refine hL.trans ?_
  have hangle := mul_le_mul_of_nonneg_left (hW.trans ha)
    (mul_nonneg (sliceRadius_pos (t T)).le (show 0 ≤ Real.pi / 2 by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le, hangle, hz']

end BryantBlueprint.SphericalEnd
