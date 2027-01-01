/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Terminal perturbations in every Euclidean direction of the marked tangent cylinder -/
noncomputable section
open Set Filter DifferentialGeometry Topology
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- Normalize an affine tangent line at a point of the unit sphere. -/
def linkTangentRay (o : RoundLink) (v : Euc 4) (hv : ⟪(o : Euc 4), v⟫ = 0) (h : ℝ) : RoundLink :=
  ⟨NormedSpace.normalize ((o : Euc 4)+h • v),mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (by
      have hi : ⟪(o : Euc 4),(o : Euc 4)+h • v⟫ = 1 := by
        rw [inner_add_right,real_inner_smul_right,hv,real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere]
        ring
      intro hh
      rw [hh,inner_zero_right] at hi
      norm_num at hi))⟩

@[simp] theorem linkTangentRay_zero (o : RoundLink) (v : Euc 4) (hv : ⟪(o : Euc 4), v⟫ = 0) :
    linkTangentRay o v hv 0 = o := by
  apply Subtype.ext
  simp [linkTangentRay,NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere o)]

theorem linkTangentRay_hasDerivAt (o : RoundLink) (v : Euc 4) (hv : ⟪(o : Euc 4), v⟫ = 0) :
    HasDerivAt (fun h => (linkTangentRay o v hv h : Euc 4)) v 0 := by
  let x := fun h : ℝ => (o : Euc 4) + h • v
  have hx : HasDerivAt x v 0 := by
    simpa only [x,id_eq,zero_add,one_smul] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (o : Euc 4)
  have he : x 0 = (o : Euc 4) := by simp [x]
  have h₁ := hx.norm_sq
  rw [he,hv,mul_zero] at h₁
  have h₂ : HasDerivAt (fun h => ‖x h‖) 0 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _),zero_div] using
      h₁.sqrt (by rw [he,norm_eq_of_mem_sphere]; norm_num)
  have hh := (h₂.inv (by rw [he,norm_eq_of_mem_sphere]; norm_num)).smul hx
  change HasDerivAt (fun h => ‖x h‖⁻¹ • x h) v 0
  simpa only [Pi.smul_apply,Pi.inv_apply,he,norm_eq_of_mem_sphere,zero_div,neg_zero,zero_smul,
    inv_one,one_smul,add_zero] using! hh

/-- Tangential and radial components in the radial Euclidean coordinates
used by the measured second zoom. -/
def terminalTangential (o : RoundLink) (w : Euc 4) : Euc 4 := w - ⟪(o : Euc 4),w⟫ • (o : Euc 4)

theorem inner_terminalTangential (o : RoundLink) (w : Euc 4) :
    ⟪(o : Euc 4),terminalTangential o w⟫ = 0 := by
  simp [terminalTangential,inner_sub_right,real_inner_smul_right,
    norm_eq_of_mem_sphere]

def terminalRay (t : Iio (0 : ℝ)) (o : RoundCylinder) (w : Euc 4) (h : ℝ) : RoundCylinder :=
  (linkTangentRay o.1 ((sliceRadius t)⁻¹ • terminalTangential o.1 w)
    (by rw [real_inner_smul_right,inner_terminalTangential,mul_zero]) h,
    o.2+h*⟪(o.1 : Euc 4),w⟫)

@[simp] theorem terminalRay_zero (t : Iio (0 : ℝ)) (o : RoundCylinder) (w : Euc 4) :
    terminalRay t o w 0 = o := by simp [terminalRay]

theorem roundZoomMap_terminalRay_hasDerivAt (t : Iio (0 : ℝ)) (o : RoundCylinder) (w : Euc 4) :
    HasDerivAt (fun h => roundZoomMap t 1 o (terminalRay t o w h)) w 0 := by
  let R := sliceRadius t
  let a := ⟪(o.1 : Euc 4),w⟫
  let v := R⁻¹ • terminalTangential o.1 w
  have horth : ⟪(o.1 : Euc 4), v⟫ = 0 := by
    rw [show v = _ from rfl,real_inner_smul_right,inner_terminalTangential,mul_zero]
  have ha : HasDerivAt (fun h : ℝ => R+h*a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add R
  have hh := (ha.smul (linkTangentRay_hasDerivAt o.1 v horth)).sub_const (R • o.1.val)
  have hev : R • v = terminalTangential o.1 w := by
    simp [v,smul_smul,show R ≠ 0 from (sliceRadius_pos t).ne']
  convert hh using 1
  · funext h
    simp only [roundZoomMap,one_mul,terminalRay,add_sub_cancel_left,R,a,v]
    rfl
  · simp only [zero_mul,add_zero,linkTangentRay_zero,hev]
    dsimp [a,terminalTangential]
    abel

/-- These same terminal rays realize an arbitrary rescaled Euclidean
displacement in the native radial model used for measured zooms. -/
theorem tendsto_roundZoomMap_terminalRay (t : Iio (0 : ℝ)) (o : RoundCylinder) (w : Euc 4)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝[≠] 0)) :
    Tendsto (fun i => roundZoomMap t (r i)⁻¹ o (terminalRay t o w (r i))) l (𝓝 w) := by
  have h := ((roundZoomMap_terminalRay_hasDerivAt t o w).tendsto_slope).comp hr
  refine h.congr' (Eventually.of_forall (fun i => ?_))
  simp only [Function.comp_apply,slope_def_module,sub_zero,terminalRay_zero,roundZoomMap,
    one_mul,smul_sub,smul_smul,mul_add,sub_self,add_zero]

end BryantBlueprint.SphericalEnd
