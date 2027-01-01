/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundTransport
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Exact signed latitude tests for two points of the unit round link -/
noncomputable section
open Set Filter Topology DifferentialGeometry Real Metric
open scoped RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- Spherical latitude is 1-Lipschitz in the intrinsic unit-sphere distance
also at its two poles. -/
theorem abs_latitude_sub_le_angle (ξ x y : RoundLink) :
    |arcsin ⟪(ξ : Euc 4), (x : Euc 4)⟫ - arcsin ⟪(ξ : Euc 4), (y : Euc 4)⟫| ≤
      sphereAngle x y := by
  have he (p q : RoundLink) : InnerProductGeometry.angle (p : Euc 4) (q : Euc 4) =
      sphereAngle p q := by simp [sphereAngle, InnerProductGeometry.angle, norm_eq_of_mem_sphere]
  have h₁ := InnerProductGeometry.angle_le_angle_add_angle (ξ : Euc 4) x y
  have h₂ := InnerProductGeometry.angle_le_angle_add_angle (ξ : Euc 4) y x
  rw [InnerProductGeometry.angle_comm (y : Euc 4) x] at h₂
  simp only [he] at h₁ h₂
  unfold sphereAngle at *
  rw [arccos_eq_pi_div_two_sub_arcsin (inner ℝ (ξ : Euc 4) x),
    arccos_eq_pi_div_two_sub_arcsin (inner ℝ (ξ : Euc 4) y)] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩

/-- Center the latitude axis along the ambient chord. The two sample
latitudes are exactly minus and plus half their intrinsic angle. -/
theorem exists_roundLink_opposite_latitudes (x y : RoundLink) (hxy : x ≠ y) :
    ∃ ξ : RoundLink,
      arcsin ⟪(ξ : Euc 4), (x : Euc 4)⟫ = -(sphereAngle x y / 2) ∧
      arcsin ⟪(ξ : Euc 4), (y : Euc 4)⟫ = sphereAngle x y / 2 := by
  let v := (y : Euc 4) - (x : Euc 4)
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun he => hxy (Subtype.ext he.symm))
  let ξ : RoundLink := ⟨NormedSpace.normalize v,mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize hv)⟩
  have hch : ‖v‖ = 2 * sin (sphereAngle x y / 2) := by
    simpa only [v,← dist_eq_norm,dist_comm (y : Euc 4) x] using roundLink_chord_eq x y
  have hsq : ‖v‖ ^ 2 = 2 - 2 * ⟪(x : Euc 4), (y : Euc 4)⟫ := by
    rw [show ‖v‖ = ‖(y : Euc 4) - (x : Euc 4)‖ from rfl,norm_sub_sq_real,
      norm_eq_of_mem_sphere x,norm_eq_of_mem_sphere y,real_inner_comm (y : Euc 4) x]
    ring
  have hy : ⟪(ξ : Euc 4), (y : Euc 4)⟫ = sin (sphereAngle x y / 2) := by
    change ⟪‖v‖⁻¹ • v,(y : Euc 4)⟫ = _
    rw [real_inner_smul_left,show ⟪v,(y : Euc 4)⟫ = 1 - ⟪(x : Euc 4),(y : Euc 4)⟫ by
      rw [show v = _ from rfl,inner_sub_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      ring]
    field_simp [(norm_pos_iff.mpr hv).ne']
    nlinarith only [hsq,congrArg (fun z : ℝ => z * ‖v‖) hch]
  have hx : ⟪(ξ : Euc 4),(x : Euc 4)⟫ = -sin (sphereAngle x y / 2) := by
    change ⟪‖v‖⁻¹ • v,(x : Euc 4)⟫ = _
    rw [real_inner_smul_left,show ⟪v,(x : Euc 4)⟫ = ⟪(x : Euc 4),(y : Euc 4)⟫ - 1 by
      rw [show v = _ from rfl,inner_sub_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
        real_inner_comm (y : Euc 4) x]
      ring]
    field_simp [(norm_pos_iff.mpr hv).ne']
    nlinarith only [hsq,congrArg (fun z : ℝ => z * ‖v‖) hch]
  have h₁ : -(π / 2) ≤ sphereAngle x y / 2 := by
    linarith only [show 0 ≤ sphereAngle x y from arccos_nonneg _,pi_pos]
  have h₂ : sphereAngle x y / 2 ≤ π / 2 :=
    div_le_div_of_nonneg_right (arccos_le_pi _) (by norm_num)
  exact ⟨ξ,by rw [hx,arcsin_neg,arcsin_sin h₁ h₂],by rw [hy,arcsin_sin h₁ h₂]⟩

end BryantBlueprint.SphericalEnd
