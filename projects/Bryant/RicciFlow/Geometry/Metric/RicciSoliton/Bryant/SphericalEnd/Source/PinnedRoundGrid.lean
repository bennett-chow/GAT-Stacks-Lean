/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundDistances
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTimeGauge

/-! # Recovering spatial markings from two finite grids in a round cylinder

Changing only the axial height of the first sample cancels the spherical
contribution to the squared distance. Once the second axial height has been
recovered, the angular inner product is a Lipschitz function of the normalized
angular squared distance, including at coincident angular coordinates.
-/
noncomputable section
open Set Filter MeasureTheory Topology Asymptotics
open DifferentialGeometry
open scoped Topology Asymptotics RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- A uniform estimate at coincident angular positions as well as distinct ones. -/
theorem abs_cos_sub_cos_le_half_sq_sub_sq (x y : ℝ) :
    |Real.cos x - Real.cos y| ≤ (1 / 2 : ℝ) * |x ^ 2 - y ^ 2| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h := mul_le_mul (Real.abs_sin_le_abs (x := (x + y) / 2))
    (Real.abs_sin_le_abs (x := (x - y) / 2)) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul ((x + y) / 2) ((x - y) / 2),
    show (x + y) / 2 * ((x - y) / 2) = (x ^ 2 - y ^ 2) / 4 by ring,
    abs_div, abs_of_pos (show 0 < (4 : ℝ) by norm_num)] at h
  norm_num only [abs_of_neg (show (-2 : ℝ) < 0 by norm_num), neg_neg]
  nlinarith only [h]

/-- Recover a single target axial height using the exact native round
distances from two aligned model marks. The angular target is arbitrary. -/
theorem roundGrid_axial_eq (t : Iio (0 : ℝ)) (x y : RoundLink) (u v z : ℝ) (huv : u ≠ v) :
    z = (u + v - (roundCylinderLength t (x, u) (y, z) ^ 2 -
      roundCylinderLength t (x, v) (y, z) ^ 2) / (u - v)) / 2 := by
  rw [roundCylinderLength_sq, roundCylinderLength_sq]
  dsimp only
  field_simp [sub_ne_zero.mpr huv]
  ring

/-- Two differentiable observed squared distances give differentiable axial
placement, even if both angular markings vary arbitrarily in time. -/
theorem roundGrid_differentiableWithinAt_axial (t : ℝ → Iio (0 : ℝ)) (x y : ℝ → RoundLink)
    (z : ℝ → ℝ) {u v : ℝ} (huv : u ≠ v) {S : Set ℝ} {T : ℝ}
    (hu : DifferentiableWithinAt ℝ
      (fun s => roundCylinderLength (t s) (x s, u) (y s, z s) ^ 2) S T)
    (hv : DifferentiableWithinAt ℝ
      (fun s => roundCylinderLength (t s) (x s, v) (y s, z s) ^ 2) S T) :
    DifferentiableWithinAt ℝ z S T := by
  have he : z = fun s => (u + v - (roundCylinderLength (t s) (x s, u) (y s, z s) ^ 2 -
      roundCylinderLength (t s) (x s, v) (y s, z s) ^ 2) / (u - v)) / 2 :=
    funext fun s => roundGrid_axial_eq (t s) (x s) (y s) u v (z s) huv
  exact he ▸ ((((hu.sub hv).div_const _).const_sub _).div_const _)

/-- The angular coordinate of an observed squared distance changes linearly
in elapsed time when its two heights, scale and squared length do. The
angular pair is allowed to coincide at the anchor time. -/
theorem roundGrid_inner_displacement (t : ℝ → Iio (0 : ℝ)) (x y : ℝ → RoundLink)
    (u z : ℝ → ℝ) {S : Set ℝ} {T : ℝ} (ht : DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T)
    (hu : DifferentiableWithinAt ℝ u S T) (hz : DifferentiableWithinAt ℝ z S T)
    (hd : DifferentiableWithinAt ℝ
      (fun s => roundCylinderLength (t s) (x s, u s) (y s, z s) ^ 2) S T) :
    (fun s => ⟪(x s : Euc 4), (y s : Euc 4)⟫ - ⟪(x T : Euc 4), (y T : Euc 4)⟫) =O[𝓝[S] T]
      (fun s => s - T) := by
  let θ := fun s => sphereAngle (x s) (y s)
  have hA (s) : θ s ^ 2 = (roundCylinderLength (t s) (x s, u s) (y s, z s) ^ 2 -
      (u s - z s) ^ 2) / (-4 * (t s : ℝ)) := by
    have hn : (t s : ℝ) < 0 := (t s).2
    have hs := Real.sq_sqrt (show 0 ≤ -4 * (t s : ℝ) by linarith)
    rw [roundCylinderLength_sq]
    dsimp only [sliceRadius, θ]
    rw [mul_pow, hs]
    field_simp [ne_of_lt hn]
    ring
  have hθ : DifferentiableWithinAt ℝ (fun s => θ s ^ 2) S T := by
    rw [show (fun s => θ s ^ 2) = _ from funext hA]
    exact (hd.sub ((hu.sub hz).pow 2)).div (ht.const_mul _)
      (by nlinarith [show (t T : ℝ) < 0 from (t T).2])
  have hcos (s) : Real.cos (θ s) = ⟪(x s : Euc 4), (y s : Euc 4)⟫ := by
    have h := abs_real_inner_le_norm (x s : Euc 4) (y s : Euc 4)
    rw [norm_eq_of_mem_sphere (x s), norm_eq_of_mem_sphere (y s), mul_one, abs_le] at h
    exact Real.cos_arccos h.1 h.2
  refine (IsBigO.of_bound (1 / 2 : ℝ) ?_).trans hθ.isBigO_sub
  filter_upwards with s
  simp only [Real.norm_eq_abs, ← hcos]
  exact abs_cos_sub_cos_le_half_sq_sub_sq (θ s) (θ T)

end BryantBlueprint.SphericalEnd
