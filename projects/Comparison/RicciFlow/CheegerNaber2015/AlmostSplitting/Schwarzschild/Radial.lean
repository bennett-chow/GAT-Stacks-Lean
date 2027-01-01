/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # The radial harmonic functions of the Euclidean Schwarzschild example -/

noncomputable section

namespace DifferentialGeometry.Schwarzschild

/-- Schwarzschild radial factor with bolt radius m. -/
def radialFactor (m r : ℝ) : ℝ := 1 - m / r

/-- The degree-one spherical harmonic has this radial amplitude. -/
def amplitude (m r : ℝ) : ℝ := r - m / 2

/-- Smooth radial primitive with Laplacian 2, normalized to vanish at the bolt. -/
def primitive (m r : ℝ) : ℝ :=
  (r ^ 2 - m ^ 2) / 3 + 2 * m * (r - m) / 3 + 2 * m ^ 2 / 3 * Real.log (r / m)

def primitiveSlope (m r : ℝ) : ℝ := 2 / 3 * (r + m + m ^ 2 / r)

@[simp] theorem primitive_bolt {m : ℝ} (hm : 0 < m) : primitive m m = 0 := by
  simp [primitive, hm.ne']

theorem hasDerivAt_primitive {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (primitive m) (primitiveSlope m r) r := by
  have h := (hasDerivAt_id r).div_const m
  have hlog := (Real.hasDerivAt_log (div_pos hr hm).ne').comp r h
  have h1 := (((hasDerivAt_id r).pow 2).sub_const (m ^ 2)).div_const 3
  have h2 := (((hasDerivAt_id r).sub_const m).const_mul (2 * m)).div_const 3
  have hh := (h1.add h2).add (hlog.const_mul (2 * m ^ 2 / 3))
  convert hh using 1
  · ext z; rfl
  · dsimp [primitiveSlope]
    field_simp

theorem hasDerivAt_primitiveSlope {m r : ℝ} (hr : 0 < r) :
    HasDerivAt (primitiveSlope m) (2 / 3 * (1 - m ^ 2 / r ^ 2)) r := by
  have h := (((hasDerivAt_id r).add_const m).add
    ((hasDerivAt_const r (m ^ 2)).div (hasDerivAt_id r) hr.ne')).const_mul (2 / 3)
  convert h using 1
  · ext z; rfl
  · dsimp; field_simp; ring

/-- The radial flux in the harmonic equation of the spherical degree-one mode. -/
theorem hasDerivAt_amplitude_flux {m r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * radialFactor m s * deriv (amplitude m) s)
      (2 * amplitude m r) r := by
  have hh : HasDerivAt (fun s : ℝ => s ^ 2 - m * s)
      (2 * amplitude m r) r := by
    convert ((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul m) using 1
    · ext s; rfl
    · dsimp [amplitude]; ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hr.ne'] with s hs
  have hd : deriv (amplitude m) s = 1 := ((hasDerivAt_id s).sub_const (m / 2)).deriv
  rw [hd]; dsimp [radialFactor]; field_simp

/-- The true radial flux of the primitive has derivative 2r². -/
theorem hasDerivAt_primitive_flux {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * radialFactor m s * deriv (primitive m) s) (2 * r ^ 2) r := by
  have hh : HasDerivAt (fun s : ℝ => 2 / 3 * (s ^ 3 - m ^ 3)) (2 * r ^ 2) r := by
    convert (((hasDerivAt_id r).pow 3).sub_const (m ^ 3)).const_mul (2 / 3) using 1
    · ext s; rfl
    · dsimp; ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  rw [(hasDerivAt_primitive hm hs).deriv]
  dsimp [radialFactor, primitiveSlope]
  field_simp [show s ≠ 0 from (Set.mem_Ioi.mp hs).ne']; ring

theorem primitive_nonneg {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) : 0 ≤ primitive m r := by
  have hsq := (sq_le_sq₀ hm.le (hm.le.trans hr)).mpr hr
  have hlog := Real.log_nonneg ((one_le_div hm).mpr hr)
  dsimp [primitive]
  positivity

theorem primitive_le_radius_sub {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) (hhi : r ≤ 1 / 2) :
    primitive m r ≤ r - m := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hm.trans_le hr) hm)
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * m ^ 2 / 3 by positivity)
  have he : 2 * m ^ 2 / 3 * (r / m - 1) = 2 * m * (r - m) / 3 := by field_simp
  rw [he] at h
  have hc : (r + 5 * m) / 3 ≤ 1 := by linarith
  dsimp [primitive]
  linarith only [h,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hr)]

theorem radialFactor_mem_unitInterval {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) :
    radialFactor m r ∈ Set.Icc (0 : ℝ) 1 := by
  have h := hm.trans_le hr
  exact ⟨sub_nonneg.mpr ((div_le_one h).mpr hr),
    sub_le_self _ (div_nonneg hm.le h.le)⟩

theorem primitiveSlope_bounds {m r : ℝ} (hm : 0 < m) (hr : m ≤ r) :
    0 ≤ primitiveSlope m r ∧ primitiveSlope m r ≤ 2 * r := by
  have h := hm.trans_le hr
  have hh : m ^ 2 / r ≤ r := (div_le_iff₀ h).mpr (by nlinarith [(sq_le_sq₀ hm.le h.le).mpr hr])
  dsimp [primitiveSlope]; constructor
  · positivity
  · nlinarith

end DifferentialGeometry.Schwarzschild
