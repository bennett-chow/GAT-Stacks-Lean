/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundDistances

/-! # Euclidean coordinates on bounded regions of a magnified round slice

Write the spherical coordinate as a unit vector of Euclidean four-space. A cylinder
point at axial displacement `h` from the center goes to the point with radius
`R+h` in that direction. The squared-distance formula below makes the distortion
uniform in both the center and the position of the bounded region.
-/
noncomputable section
open Metric Set DifferentialGeometry DifferentialGeometry.Geometry Manifold Real
open scoped RealInnerProductSpace Manifold
namespace BryantBlueprint.SphericalEnd

/-- Radial Euclidean coordinates, translated so the given round point is the origin. -/
def roundZoomMap (t : Iio (0 : ℝ)) (k : ℝ) (o x : RoundCylinder) : Euc 4 :=
  (k * sliceRadius t + k * (x.2 - o.2)) • x.1.val - (k * sliceRadius t) • o.1.val

@[simp] theorem roundZoomMap_center (t : Iio (0 : ℝ)) (k : ℝ) (o : RoundCylinder) :
    roundZoomMap t k o o = 0 := by simp [roundZoomMap]

private theorem radial_dist_sq (a b : ℝ) (x y : RoundLink) :
    dist (a • x.val) (b • y.val) ^ 2 =
      (a - b) ^ 2 + a*b*dist x.val y.val^2 := by
  simp only [dist_eq_norm,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,
    mul_one,sq_abs,one_pow,real_inner_smul_left,real_inner_smul_right]
  ring

theorem roundZoomMap_dist_sq (t : Iio (0 : ℝ)) (k : ℝ) (o x y : RoundCylinder) :
    let r := k * sliceRadius t
    let a := k * (x.2 - o.2)
    let b := k * (y.2 - o.2)
    dist (roundZoomMap t k o x) (roundZoomMap t k o y) ^ 2 =
      (k * (x.2 - y.2)) ^ 2 + ((r+a)*dist x.1.val y.1.val) * ((r+b)*dist x.1.val y.1.val) := by
  simp only [roundZoomMap,dist_sub_right,radial_dist_sq]
  ring

theorem roundCylinderLength_components (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    sliceRadius t * sphereAngle x.1 y.1 ≤ roundCylinderLength t x y ∧
      |x.2 - y.2| ≤ roundCylinderLength t x y := by
  have h := roundCylinderLength_sq t x y
  have hL : 0 ≤ roundCylinderLength t x y := ENNReal.toReal_nonneg
  constructor
  · nlinarith [sq_nonneg (x.2-y.2)]
  · rw [← sq_le_sq₀ (abs_nonneg _) hL,sq_abs]
    nlinarith [sq_nonneg (sliceRadius t * sphereAngle x.1 y.1)]

private theorem chord_bounds (x y : RoundLink) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (ha : sphereAngle x y ≤ 2 * δ) :
    (1-δ) * sphereAngle x y ≤ dist x.val y.val ∧ dist x.val y.val ≤ sphereAngle x y := by
  let q := sphereAngle x y/2
  have hq : 0 ≤ q := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hqd : q ≤ δ := by dsimp [q]; linarith
  have hq₂ : q^2 ≤ δ := by nlinarith [sq_le_sq₀ hq hδ |>.mpr hqd,mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hc := mul_le_mul_of_nonneg_right hq₂ hq
  have hθ : sphereAngle x y = 2*q := by dsimp [q]; ring
  rw [roundLink_chord_eq]
  change (1-δ) * sphereAngle x y ≤ 2*sin q ∧ 2*sin q ≤ sphereAngle x y
  rw [hθ]
  constructor
  · nlinarith [sin_ge_sub_cube hq,mul_nonneg hq hδ]
  · linarith [sin_le hq]

/-- Multiplicative estimate for any two points whose rescaled axial displacements
and mutual angle are small compared with the radius of the spherical factor. -/
theorem roundZoomMap_dist_bounds (t : Iio (0 : ℝ)) {k δ : ℝ} (hk : 0 < k)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (o x y : RoundCylinder)
    (hx : |x.2 - o.2| ≤ δ * sliceRadius t) (hy : |y.2 - o.2| ≤ δ * sliceRadius t)
    (ha : sphereAngle x.1 y.1 ≤ 2 * δ) :
    (1 - δ)^2 * (k * roundCylinderLength t x y) ≤
      dist (roundZoomMap t k o x) (roundZoomMap t k o y) ∧
    dist (roundZoomMap t k o x) (roundZoomMap t k o y) ≤
      (1 + δ) * (k * roundCylinderLength t x y) := by
  let r := k * sliceRadius t
  let θ := sphereAngle x.1 y.1
  let d := dist x.1.val y.1.val
  let z := k * (x.2 - y.2)
  let X := r + k * (x.2 - o.2)
  let Y := r + k * (y.2 - o.2)
  let l := (1-δ)^2
  let u := 1+δ
  have hr : 0 ≤ r := mul_nonneg hk.le (sliceRadius_pos t).le
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hd : 0 ≤ d := dist_nonneg
  have h1 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have ⟨hd₁,hd₂⟩ := chord_bounds x.1 y.1 hδ hδ₁ ha
  have hradius (w : ℝ) (hw : |w| ≤ δ*sliceRadius t) :
      (1-δ)*r ≤ r + k*w ∧ r + k*w ≤ u*r := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hw
    dsimp [r,u]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlo hk.le,
      mul_le_mul_of_nonneg_left hhi hk.le]
  have hfactor (F : ℝ) (hF : (1-δ)*r ≤ F ∧ F ≤ u*r) :
      l * (r*θ) ≤ F*d ∧ F*d ≤ u*(r*θ) := by
    have hF₀ := (mul_nonneg h1 hr).trans hF.1
    constructor
    · calc
        _ = ((1-δ)*r)*((1-δ)*θ) := by dsimp [l]; ring
        _ ≤ _ := mul_le_mul hF.1 hd₁ (mul_nonneg h1 hθ) hF₀
    · calc
        _ ≤ (u*r)*θ := mul_le_mul hF.2 hd₂ hd (hF₀.trans hF.2)
        _ = _ := by ring
  obtain ⟨hx₁,hx₂⟩ := hfactor X (hradius _ hx)
  obtain ⟨hy₁,hy₂⟩ := hfactor Y (hradius _ hy)
  have hl : 0 ≤ l := sq_nonneg _
  have hlu : l ≤ 1 := by dsimp [l]; nlinarith [mul_nonneg hδ h1]
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hscaled : (k*roundCylinderLength t x y)^2 = (r*θ)^2 + z^2 := by
    rw [mul_pow,roundCylinderLength_sq]
    dsimp [r,θ,z]
    ring
  have he := roundZoomMap_dist_sq t k o x y
  change _ = z^2 + (X*d)*(Y*d) at he
  have hh₁ := mul_le_mul hx₁ hy₁ (mul_nonneg hl (mul_nonneg hr hθ))
    ((mul_nonneg hl (mul_nonneg hr hθ)).trans hx₁)
  have hh₂ := mul_le_mul hx₂ hy₂ ((mul_nonneg hl (mul_nonneg hr hθ)).trans hy₁)
    (mul_nonneg (zero_le_one.trans hu) (mul_nonneg hr hθ))
  have hz₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlu 2) (sq_nonneg z)
  have hz₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hu 2) (sq_nonneg z)
  have hL : 0 ≤ k * roundCylinderLength t x y := mul_nonneg hk.le ENNReal.toReal_nonneg
  constructor
  · apply (sq_le_sq₀ (mul_nonneg hl hL) dist_nonneg).mp
    rw [mul_pow,hscaled,he]
    nlinarith only [hh₁,hz₁]
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (zero_le_one.trans hu) hL)).mp
    rw [mul_pow,hscaled,he]
    nlinarith only [hh₂,hz₂]

end BryantBlueprint.SphericalEnd
