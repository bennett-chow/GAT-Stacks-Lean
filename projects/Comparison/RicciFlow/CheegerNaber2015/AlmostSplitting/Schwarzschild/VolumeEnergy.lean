/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.Radial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Integrated radial bounds for the Schwarzschild splitting example -/

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace DifferentialGeometry.Schwarzschild

/-- A full spherical and periodic circle slice, with an axial interval of width w. -/
def shellFactor (m w : ℝ) : ℝ := 16 * Real.pi ^ 2 * m * w

/-- The radial integral of the Riemannian density on a cylinder. -/
def shellVolume (m w a b : ℝ) : ℝ := shellFactor m w * ∫ r in a..b, r ^ 2

theorem shellVolume_eq (m w a b : ℝ) :
    shellVolume m w a b = shellFactor m w * ((b ^ 3 - a ^ 3) / 3) := by
  unfold shellVolume
  rw [integral_pow]
  norm_num

/-- Volume per unit mass of the inner block contained in the true geodesic ball. -/
def innerVolumeFactor (S : ℝ) : ℝ :=
  16 * Real.pi ^ 2 * (S / 4) * ((S / 8) ^ 3 - (S / 16) ^ 3) / 3

theorem innerVolumeFactor_pos {S : ℝ} (hS : 0 < S) : 0 < innerVolumeFactor S := by
  dsimp [innerVolumeFactor]; ring_nf; positivity

theorem inner_block_volume (m S : ℝ) :
    shellVolume m (S / 4) (S / 16) (S / 8) = m * innerVolumeFactor S := by
  rw [shellVolume_eq]; unfold shellFactor innerVolumeFactor; ring

theorem radial_squared_hessian_integral {m S : ℝ} (hm : 0 < m) (hS : 0 ≤ S) :
    (∫ r in m..m+S, r ^ 2 * (m / r ^ 2) ^ 2) =
      m ^ 2 * (1 / m - 1 / (m + S)) := by
  have hr (x : ℝ) (hx : x ∈ uIcc m (m + S)) : 0 < x := by
    rw [uIcc_of_le (by linarith)] at hx
    exact hm.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ uIcc m (m + S)) :
      HasDerivAt (fun r : ℝ => -(m ^ 2) / r) (x ^ 2 * (m / x ^ 2) ^ 2) x := by
    convert (hasDerivAt_const x (-(m ^ 2))).div (hasDerivAt_id x) (hr x hx).ne' using 1
    · ext; rfl
    · dsimp; field_simp [(hr x hx).ne']; ring
  have hc : ContinuousOn (fun r : ℝ => r ^ 2 * (m / r ^ 2) ^ 2) (uIcc m (m + S)) :=
    (continuousOn_id.pow 2).mul ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero _ (hr x hx).ne')).pow 2)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

theorem radial_squared_hessian_integral_le {m S : ℝ} (hm : 0 < m) (hS : 0 ≤ S) :
    (∫ r in m..m+S, r ^ 2 * (m / r ^ 2) ^ 2) ≤ m := by
  rw [radial_squared_hessian_integral hm hS]
  have h : m ^ 2 * (1 / m) = m := by field_simp
  rw [mul_sub, h]
  exact sub_le_self _ (by positivity)

theorem radial_squared_gram_integral {m S : ℝ} (hm : 0 < m) (hS : 0 ≤ S) :
    (∫ r in m..m+S, r ^ 2 * (m / r) ^ 2) = m ^ 2 * S := by
  have heq : (∫ r in m..m+S, r ^ 2 * (m / r) ^ 2) = ∫ _ in m..m+S, m ^ 2 := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    field_simp [(hm.trans_le hx.1).ne']
  rw [heq,intervalIntegral.integral_const]; simp [mul_comm]

theorem ball_average_le_of_shell_bound {m c v e A : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hv : c * m ≤ v) (he : e ≤ m * A) (hA : 0 ≤ A) : e / v ≤ A / c := by
  apply (div_le_div_iff₀ ((mul_pos hc hm).trans_le hv) hc).mpr
  calc
    e * c ≤ m * A * c := mul_le_mul_of_nonneg_right he hc.le
    _ = A * (c * m) := by ring
    _ ≤ A * v := mul_le_mul_of_nonneg_left hv hA

end DifferentialGeometry.Schwarzschild
