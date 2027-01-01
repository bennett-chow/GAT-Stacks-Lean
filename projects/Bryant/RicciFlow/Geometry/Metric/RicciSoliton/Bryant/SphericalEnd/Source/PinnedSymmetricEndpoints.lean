/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundMotion
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Symmetric regular endpoint pairs around arbitrary marked cylinder points -/
noncomputable section
open Set Topology DifferentialGeometry Real
open scoped RealInnerProductSpace Topology
namespace BryantBlueprint.SphericalEnd

/-- Geodesic symmetry about a cylinder point. Angular reflection fixes its
ambient radius, and reflection of the line fixes its axial height. -/
def roundSymmetry (o : RoundCylinder) : RoundMotion :=
  ⟨(ℝ ∙ (o.1 : Euc 4)).reflection,-1,Or.inr rfl,2*o.2⟩

theorem roundSymmetry_angular_val (o : RoundCylinder) (x : RoundLink) :
    ((roundSymmetry o).angular x : Euc 4) =
      (2*⟪(o.1 : Euc 4), (x : Euc 4)⟫) • (o.1 : Euc 4) - (x : Euc 4) := by
  change (ℝ ∙ (o.1 : Euc 4)).reflection x = _
  rw [Submodule.reflection_singleton_apply,norm_eq_of_mem_sphere]
  norm_num only [RCLike.ofReal_one,one_pow,div_one]
  rw [two_smul,← add_smul,two_mul]

theorem roundSymmetry_involutive (o : RoundCylinder) :
    Function.Involutive (roundSymmetry o).map := by
  intro x
  apply Prod.ext
  · apply Subtype.ext
    exact Submodule.reflection_reflection _ _
  · change -1*(-1*x.2+2*o.2)+2*o.2 = x.2
    ring

def roundSymmetryHomeomorph (o : RoundCylinder) : RoundCylinder ≃ₜ RoundCylinder :=
  let A := roundSymmetry o
  let hc : Continuous A.map :=
    ((A.rotation.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
      (fun p : RoundCylinder => (A.angular p.1).2)).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const)
  ⟨(roundSymmetry_involutive o).toPerm _,hc,hc⟩

theorem dense_open_symmetric_pairs (o : RoundCylinder) {U : Set RoundCylinder}
    (hU : IsOpen U) (hd : Dense U) :
    IsOpen (U ∩ (roundSymmetry o).map ⁻¹' U) ∧ Dense (U ∩ (roundSymmetry o).map ⁻¹' U) := by
  let h := roundSymmetryHomeomorph o
  have hopen := hU.preimage h.continuous
  have hd' : Dense (h ⁻¹' U) := h.isOpenQuotientMap.dense_preimage_iff.mpr hd
  exact ⟨hU.inter hopen,hd.inter_of_isOpen_left hd' hU⟩

private theorem cos_angle_of_unit (u v : RoundLink) :
    cos (sphereAngle u v) = ⟪(u : Euc 4), (v : Euc 4)⟫ := by
  have h := abs_real_inner_le_norm (u : Euc 4) (v : Euc 4)
  rw [norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,mul_one,abs_le] at h
  exact cos_arccos h.1 h.2

theorem roundSymmetry_fixes (o : RoundCylinder) : (roundSymmetry o).map o = o := by
  apply Prod.ext
  · apply Subtype.ext
    rw [show (((roundSymmetry o).map o).1 : Euc 4) = ((roundSymmetry o).angular o.1 : Euc 4)
      from rfl,roundSymmetry_angular_val,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    module
  · change -1*o.2+2*o.2 = o.2
    ring

/-- In the angular injectivity half-sphere, the centre lies exactly on the
minimizing segment between a point and its geodesic reflection. The radius
and height difference may be arbitrary. -/
theorem roundSymmetry_midpoint (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (hθ : sphereAngle o.1 x.1 ≤ π / 2) :
    roundCylinderLength t x o + roundCylinderLength t o ((roundSymmetry o).map x) =
      roundCylinderLength t x ((roundSymmetry o).map x) := by
  let S := roundSymmetry o
  have hsg : sphereAngle x.1 o.1 = sphereAngle o.1 x.1 := by
    unfold sphereAngle
    rw [real_inner_comm]
  have hs : sphereAngle x.1 (S.map x).1 = 2*sphereAngle o.1 x.1 := by
    change arccos ⟪(x.1 : Euc 4),((roundSymmetry o).angular x.1 : Euc 4)⟫ = _
    rw [roundSymmetry_angular_val,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,real_inner_comm (x.1 : Euc 4) o.1,
      ← cos_angle_of_unit]
    rw [hsg]
    rw [show 2*cos (sphereAngle o.1 x.1)*cos (sphereAngle o.1 x.1)-1 =
      cos (2*sphereAngle o.1 x.1) by rw [cos_two_mul]; ring]
    exact arccos_cos (by linarith [show 0 ≤ sphereAngle o.1 x.1 from arccos_nonneg _])
      (by linarith)
  have hxo : roundCylinderLength t x o = roundCylinderLength t o x := by
    unfold roundCylinderLength cylinderSliceEDist
    rw [DifferentialGeometry.riemannianEDistOf_comm]
  have h₁ : roundCylinderLength t o (S.map x) = roundCylinderLength t x o := by
    rw [hxo,← S.length_map t o x,roundSymmetry_fixes]
  have h₂ : roundCylinderLength t x (S.map x) = 2*roundCylinderLength t x o := by
    apply (sq_eq_sq₀ (show 0 ≤ roundCylinderLength t x _ from ENNReal.toReal_nonneg)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ENNReal.toReal_nonneg)).mp
    change roundCylinderLength t x (S.map x)^2 = (2*roundCylinderLength t x o)^2
    rw [mul_pow (2 : ℝ) (roundCylinderLength t x o),roundCylinderLength_sq,roundCylinderLength_sq,
      hs,hsg]
    change _ + (x.2-(-1*x.2+2*o.2))^2 = _
    ring
  rw [h₁,h₂]
  ring

end BryantBlueprint.SphericalEnd
