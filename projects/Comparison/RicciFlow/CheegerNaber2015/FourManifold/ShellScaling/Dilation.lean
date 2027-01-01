/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.CoverLift

/-! Radial homotheties in the canonical quotient model and its Cartesian covering. -/
noncomputable section
open Manifold Set Metric Filter Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩

/-- Positive multiplication on the open ray. -/
def radiusDilation (s : ℝ) (hs : 0 < s) : positiveRadius ≃ₘ⟮𝓘(ℝ),𝓘(ℝ)⟯ positiveRadius where
  toFun x := ⟨s*x.val,mul_pos hs x.property⟩
  invFun x := ⟨s⁻¹*x.val,mul_pos (inv_pos.mpr hs) x.property⟩
  left_inv x := Subtype.ext (by field_simp)
  right_inv x := Subtype.ext (by field_simp)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp
    (contMDiff_const.mul contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff positiveRadius _).mp
    (contMDiff_const.mul contMDiff_subtype_val)

/-- Dilation acts only on the radial variable of the quotient. -/
def roundShellDilation (Q : RoundSphereQuotient V 3) (s : ℝ) (hs : 0 < s) :
    (positiveRadius × Q.Q) ≃ₘ⟮J,J⟯ (positiveRadius × Q.Q) :=
  (radiusDilation s hs).prodCongr (Diffeomorph.refl (𝓡 3) Q.Q ∞)

theorem roundShellDilation_cover (Q : RoundSphereQuotient V 3) {s : ℝ} (hs : 0 < s)
    {x : V} (hx : x ≠ 0) :
    roundShellDilation Q s hs (roundShellCover Q x) = roundShellCover Q (s • x) := by
  let r : positiveRadius := ⟨‖x‖,norm_pos_iff.mpr hx⟩
  let u : sphere (0 : V) 1 := ⟨‖x‖⁻¹ • x,by simp [norm_smul,norm_ne_zero_iff.mpr hx]⟩
  have hx' : r.val • u.val = x := by
    change ‖x‖ • ‖x‖⁻¹ • x = x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  have he : s • x = (radiusDilation s hs r).val • u.val := by
    calc
      _ = s • (r.val • u.val) := congrArg (s • ·) hx'.symm
      _ = _ := by rw [smul_smul]; rfl
  rw [he,roundShellCover_smul_of_direction,← hx',roundShellCover_smul_of_direction]
  rfl

private theorem mfderiv_radiusDilation (s : ℝ) (hs : 0 < s) (p : positiveRadius) (u : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (radiusDilation s hs) p u = s*u := by
  let L := s • ContinuousLinearMap.id ℝ ℝ
  let φ := radiusDilation s hs
  have h : (Subtype.val : positiveRadius → ℝ) ∘ φ = L ∘ Subtype.val := rfl
  have he := mfderiv_comp_apply p ((contMDiff_subtype_val (U := positiveRadius)
    (I := 𝓘(ℝ)) (n := ∞)).mdifferentiableAt (by simp)) (φ.contMDiff.mdifferentiableAt (by simp)) u
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) L p.val :=
    (L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
  have hi := (contMDiff_subtype_val (U := positiveRadius) (I := 𝓘(ℝ)) (n := ∞)).mdifferentiableAt
    (by simp) (x := p)
  erw [mfderiv_subtype_val_apply,h,mfderiv_comp_apply p hm hi,mfderiv_subtype_val_apply] at he
  change _ = mfderiv 𝓘(ℝ) 𝓘(ℝ) φ p u at he
  rw [mfderiv_eq_fderiv,L.fderiv] at he
  exact he.symm

theorem inner_roundShellDilation (Q : RoundSphereQuotient V 3) {s : ℝ} (hs : 0 < s)
    (p : positiveRadius × Q.Q) (u v : TangentSpace J p) :
    let φ := roundShellDilation Q s hs
    let q := smoothConeMetric Q.gQuot
    q.inner (φ p) (mfderiv J J φ p u) (mfderiv J J φ p v) = s^2*q.inner p u v := by
  intro φ q
  have hd (w : TangentSpace J p) : mfderiv J J φ p w = (s*w.1,w.2) := by
    change mfderiv J J (Prod.map (radiusDilation s hs) id) p w = _
    rw [mfderiv_prodMap ((radiusDilation s hs).contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_id,mfderiv_id]
    exact Prod.ext (mfderiv_radiusDilation s hs p.1 w.1) rfl
  rw [hd,hd]
  change (smoothConeMetric Q.gQuot).inner _ _ _ = _ * (smoothConeMetric Q.gQuot).inner _ _ _
  erw [smoothConeMetric_inner Q.gQuot (φ p),smoothConeMetric_inner Q.gQuot p]
  change s*u.1*(s*v.1)+(s*p.1.val)^2*Q.gQuot.inner p.2 u.2 v.2 =
    s^2*(u.1*v.1+p.1.val^2*Q.gQuot.inner p.2 u.2 v.2)
  ring

end DifferentialGeometry.FourManifold
