/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarMap
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # Differential of the original polar parametrization -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild.Polar

def planeVelocity (m : ℝ) (w v : Coordinates) : E2 :=
  let ρ := rho m (w 0)
  let θ := w 1 / (2 * m)
  (2 * m / ρ * v 0) • circle θ + (ρ / (2 * m) * v 1) • circleTangent θ

def directionVelocity (w v : Coordinates) : E3 :=
  let a := latitudeFactor (w 2)
  (v 2 / a) • meridian (w 2) (w 3) + (a * v 3) • azimuth (w 3)

def polarVelocity (w v : Coordinates) : E3 :=
  Real.exp (w 4) • (v 4 • directionMap w + directionVelocity w v)

theorem fderiv_planeMap {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates) :
    fderiv ℝ (planeMap m) w.val v = planeVelocity m w.val v := by
  have hρ := (hasDerivAt_rho hm w.property.1).comp_hasFDerivAt w.val (coordinate 0).hasFDerivAt
  have hτ := ((hasDerivAt_id _).div_const (2 * m)).comp_hasFDerivAt w.val
    (coordinate 1).hasFDerivAt
  have hθ := (hasDerivAt_circle _).hasFDerivAt.comp w.val hτ
  have h := DFunLike.congr_fun (hρ.smul hθ).fderiv v
  change fderiv ℝ (planeMap m) w.val v = _ at h
  rw [h]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  dsimp [planeVelocity,coordinate]
  module

theorem fderiv_directionMap {m : ℝ} (w : regular m) (v : Coordinates) :
    fderiv ℝ directionMap w.val v = directionVelocity w.val v := by
  have ha := (hasDerivAt_latitudeFactor w.property.2).comp_hasFDerivAt w.val
    (coordinate 2).hasFDerivAt
  have hφ := (hasDerivAt_horizontal _).hasFDerivAt.comp w.val (coordinate 3).hasFDerivAt
  have h := DFunLike.congr_fun
    ((ha.smul hφ).add ((coordinate 2).hasFDerivAt.smul_const north)).fderiv v
  change fderiv ℝ directionMap w.val v = _ at h
  rw [h]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  dsimp [directionVelocity,coordinate,meridian]
  have ha₀ : latitudeFactor (w.val 2) ≠ 0 := (latitudeFactor_pos w.property.2).ne'
  simp only [smul_add,smul_smul]
  rw [div_mul_cancel₀ _ ha₀]
  module

theorem fderiv_polarMap {m : ℝ} (w : regular m) (v : Coordinates) :
    fderiv ℝ polarMap w.val v = polarVelocity w.val v := by
  have he := (Real.hasDerivAt_exp _).comp_hasFDerivAt w.val (coordinate 4).hasFDerivAt
  have hd := ((contDiffOn_directionMap m).contDiffAt ((regular m).isOpen.mem_nhds w.property)
    |>.differentiableAt (by simp)).hasFDerivAt
  have h := DFunLike.congr_fun (he.smul hd).fderiv v
  change fderiv ℝ polarMap w.val v = _ at h
  rw [h]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul, fderiv_directionMap w v]
  dsimp [polarVelocity,coordinate]
  module

theorem fderiv_ambientMap {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates) :
    fderiv ℝ (ambientMap m) w.val v =
      WithLp.toLp 2 (planeVelocity m w.val v,polarVelocity w.val v) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E2 E3).symm
  have hP := ((contDiffOn_planeMap hm).contDiffAt ((regular m).isOpen.mem_nhds w.property)
    |>.differentiableAt (by simp)).hasFDerivAt
  have hY := ((Real.hasDerivAt_exp _).comp_hasFDerivAt w.val
    (coordinate 4).hasFDerivAt).smul (((contDiffOn_directionMap m).contDiffAt
      ((regular m).isOpen.mem_nhds w.property)).differentiableAt (by simp)).hasFDerivAt
  have hY' : DifferentiableAt ℝ polarMap w.val := hY.differentiableAt
  have h := DFunLike.congr_fun (L.hasFDerivAt.comp w.val (hP.prodMk hY'.hasFDerivAt)).fderiv v
  change fderiv ℝ (ambientMap m) w.val v = _ at h
  rw [h]
  change WithLp.toLp 2 (fderiv ℝ (planeMap m) w.val v,fderiv ℝ polarMap w.val v) = _
  rw [fderiv_planeMap hm w v,fderiv_polarMap w v]

theorem mfderiv_chartMap {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates) :
    mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w v =
      WithLp.toLp 2 (planeVelocity m w.val v,polarVelocity w.val v) := by
  let D := (mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (chartMap m) w v)
  have hd := ((contDiffOn_ambientMap hm).contDiffAt ((regular m).isOpen.mem_nhds w.property)
    |>.differentiableAt (by simp))
  have h₁ := mfderiv_comp w ((contMDiff_subtype_val (I := 𝓘(ℝ,Model)) (U := chartDomain)
    (n := ∞)).mdifferentiableAt (by simp)) ((contMDiff_chartMap hm).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp w hd.mdifferentiableAt ((contMDiff_subtype_val
    (I := 𝓘(ℝ,Coordinates)) (U := regular m) (n := ∞)).mdifferentiableAt (by simp))
  have h := (congrArg (fun K => K v) h₁).symm.trans (congrArg (fun K => K v) h₂)
  change mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,Model) Subtype.val _ D =
    mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Model) (ambientMap m) w.val
      (mfderiv 𝓘(ℝ,Coordinates) 𝓘(ℝ,Coordinates) Subtype.val w v) at h
  erw [mfderiv_subtype_val_apply (I := 𝓘(ℝ,Model)) chartDomain,
    mfderiv_subtype_val_apply (I := 𝓘(ℝ,Coordinates)) (regular m) w v,mfderiv_eq_fderiv] at h
  exact h.trans (fderiv_ambientMap hm w v)

end DifferentialGeometry.Schwarzschild.Polar
