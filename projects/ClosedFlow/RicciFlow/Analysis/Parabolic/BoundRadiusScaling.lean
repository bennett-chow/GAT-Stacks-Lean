/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BoundRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact parabolic scaling of bound radii, including infinity
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped ENNReal
namespace DifferentialGeometry.Analysis.Parabolic

/-- Exact admissibility under parabolic change of units with positive length scale `L`. -/
theorem isParabolicBoundRadius_rescale_iff {X : Type*}
    (d : ℝ → X → X → ℝ≥0∞) (F : ℝ → X → ℝ) (I : Set ℝ)
    (x : X) (τ t L r : ℝ) (hL : 0 < L) :
    IsParabolicBoundRadius
      (fun s x y => ENNReal.ofReal L * d (τ+s/L^2) x y)
      (fun s y => F (τ+s/L^2) y / L^2)
      ((fun s => τ+s/L^2) ⁻¹' I) x t (L*r) ↔
    IsParabolicBoundRadius d F I x (τ+t/L^2) r := by
  have hL2 : 0 < L^2 := sq_pos_of_pos hL
  have hball (y : X) : ENNReal.ofReal L * d (τ+t/L^2) x y < ENNReal.ofReal (L*r) ↔
      d (τ+t/L^2) x y < ENNReal.ofReal r := by
    rw [ENNReal.ofReal_mul hL.le]
    simpa only [mul_comm] using ENNReal.mul_lt_mul_iff_left
      (a := d (τ+t/L^2) x y) (b := ENNReal.ofReal r)
      (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top
  have htime (s : ℝ) : |s-t| ≤ (L*r)^2 ↔ |(τ+s/L^2)-(τ+t/L^2)| ≤ r^2 := by
    have he : (τ+s/L^2)-(τ+t/L^2) = (s-t)/L^2 := by ring
    rw [he,abs_div,abs_of_pos hL2,div_le_iff₀ hL2]
    ring_nf
  have hcurv (z : ℝ) : z/L^2 ≤ (L*r)⁻¹^2 ↔ z ≤ r⁻¹^2 := by
    rw [div_le_iff₀ hL2]
    have he : (L*r)⁻¹^2 * L^2 = r⁻¹^2 := by
      rw [mul_inv_rev,mul_pow]
      calc
        r⁻¹^2 * L⁻¹^2 * L^2 = r⁻¹^2 * (L⁻¹ * L)^2 := by ring
        _ = r⁻¹^2 := by simp [hL.ne']
    rw [he]
  constructor
  · intro h
    refine ⟨(mul_pos_iff_of_pos_left hL).mp h.1,?_⟩
    intro s hs hst y hy
    let u := L^2*(s-τ)
    have hu : τ+u/L^2 = s := by dsimp [u]; field_simp; ring
    have hui : u ∈ (fun s => τ+s/L^2) ⁻¹' I := by simpa [hu] using hs
    have hut : |u-t| ≤ (L*r)^2 := (htime u).mpr (by simpa [hu] using hst)
    have hb := h.2 u hui hut y ((hball y).mpr hy)
    exact (hcurv (F s y)).mp (by simpa only [hu] using hb)
  · intro h
    refine ⟨mul_pos hL h.1,?_⟩
    intro s hs hst y hy
    exact (hcurv _).mpr (h.2 (τ+s/L^2) hs ((htime s).mp hst) y ((hball y).mp hy))

/-- The extended supremum scales as a length, with no finiteness assumption. -/
theorem parabolicBoundRadius_rescale {X : Type*}
    (d : ℝ → X → X → ℝ≥0∞) (F : ℝ → X → ℝ) (I : Set ℝ)
    (x : X) (τ t L : ℝ) (hL : 0 < L) :
    parabolicBoundRadius
      (fun s x y => ENNReal.ofReal L * d (τ+s/L^2) x y)
      (fun s y => F (τ+s/L^2) y / L^2)
      ((fun s => τ+s/L^2) ⁻¹' I) x t =
    ENNReal.ofReal L * parabolicBoundRadius d F I x (τ+t/L^2) := by
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hr
    have he : L*(r/L) = r := mul_div_cancel₀ _ hL.ne'
    have hold := (isParabolicBoundRadius_rescale_iff d F I x τ t L (r/L) hL).mp
      (by simpa only [he] using hr)
    have hle : ENNReal.ofReal L * ENNReal.ofReal (r/L) ≤
        ENNReal.ofReal L * parabolicBoundRadius d F I x (τ+t/L^2) :=
      mul_le_mul le_rfl hold.le_radius zero_le zero_le
    rw [← ENNReal.ofReal_mul hL.le,he] at hle
    exact hle
  · rw [parabolicBoundRadius,ENNReal.mul_iSup]
    apply iSup_le
    intro r
    rw [ENNReal.mul_iSup]
    apply iSup_le
    intro hr
    have hnew := (isParabolicBoundRadius_rescale_iff d F I x τ t L r hL).mpr hr
    simpa only [ENNReal.ofReal_mul hL.le] using hnew.le_radius

end DifferentialGeometry.Analysis.Parabolic
