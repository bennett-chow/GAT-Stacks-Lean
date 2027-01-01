/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Smul
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! # Radial homeomorphism to an open disk bundle

Fibrewise radial compression identifies the original total space of a continuous Riemannian
bundle with its open disk bundle of any positive radius. Both directions are continuous in
the original bundle topology. No compactness or finite-dimensionality assumption is needed.
-/

public section
open Bundle Set Metric
noncomputable section
namespace Smoothability
variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- Fibrewise radial compression to a positive-radius disk bundle, retaining the original
base point, fibres and total-space topology. -/
@[expose] def bundleBallHomeomorph {r : ℝ} (hr : 0 < r) :
    TotalSpace F E ≃ₜ {p : TotalSpace F E | ‖p.2‖ < r} where
  toFun p := ⟨⟨p.proj, r • OpenPartialHomeomorph.univUnitBall p.2⟩, by
    change ‖r • OpenPartialHomeomorph.univUnitBall p.2‖ < r
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h := mem_ball_zero_iff.mp (OpenPartialHomeomorph.univUnitBall.map_source
      (mem_univ p.2))
    exact (mul_lt_mul_of_pos_left h hr).trans_eq (mul_one r)⟩
  invFun p := ⟨p.val.proj, OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • p.val.2)⟩
  left_inv p := by
    refine Eq.trans ?_ (TotalSpace.eta p)
    apply congrArg (TotalSpace.mk p.proj)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ p.2)
  right_inv p := by
    apply Subtype.ext
    have hv : r⁻¹ • p.val.2 ∈ ball (0 : E p.val.proj) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
      exact (inv_mul_lt_iff₀ hr).mpr
        (by simpa only [mul_one] using (show ‖p.val.2‖ < r from p.property))
    refine Eq.trans ?_ (TotalSpace.eta p.val)
    apply congrArg (TotalSpace.mk p.val.proj)
    rw [OpenPartialHomeomorph.univUnitBall.right_inv hv, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hn := TauCeti.continuous_norm_bundle F E
    have hc : Continuous (fun p : TotalSpace F E => r * (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹) :=
      continuous_const.mul ((continuous_const.add (hn.pow 2)).sqrt.inv₀
        fun p => Real.sqrt_ne_zero'.mpr (show 0 < 1 + ‖p.2‖ ^ 2 by positivity))
    simpa only [OpenPartialHomeomorph.univUnitBall_apply, mul_smul, id_eq, TotalSpace.mk'] using
      hc.smul_totalSpace (φ := id) continuous_id
  continuous_invFun := by
    let S := {p : TotalSpace F E | ‖p.2‖ < r}
    let g : S → TotalSpace F E := fun p => ⟨p.val.proj, r⁻¹ • p.val.2⟩
    have hg : Continuous g := continuous_const.smul_totalSpace continuous_subtype_val
    have hn : Continuous (fun p : S => ‖(g p).2‖) :=
      (TauCeti.continuous_norm_bundle F E).comp hg
    have hnorm (p : S) : ‖(g p).2‖ < 1 := by
      change ‖r⁻¹ • p.val.2‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
      exact (inv_mul_lt_iff₀ hr).mpr
        (by simpa only [mul_one] using (show ‖p.val.2‖ < r from p.property))
    have hc : Continuous (fun p : S => (Real.sqrt (1 - ‖(g p).2‖ ^ 2))⁻¹) :=
      (continuous_const.sub (hn.pow 2)).sqrt.inv₀ fun p => Real.sqrt_ne_zero'.mpr
        (show 0 < 1 - ‖(g p).2‖ ^ 2 by nlinarith [hnorm p, norm_nonneg (g p).2])
    simpa only [OpenPartialHomeomorph.univUnitBall_symm_apply] using hc.smul_totalSpace hg

variable {r : ℝ} (hr : 0 < r)

/-- The radial map on actual fibre representatives. -/
theorem bundleBallHomeomorph_apply (p : TotalSpace F E) :
    (bundleBallHomeomorph F E hr p).val =
      ⟨p.proj, r • OpenPartialHomeomorph.univUnitBall p.2⟩ := rfl

/-- The inverse expands the actual fibre vector, with its original base retained. -/
theorem bundleBallHomeomorph_symm_apply (p : {p : TotalSpace F E | ‖p.2‖ < r}) :
    (bundleBallHomeomorph F E hr).symm p =
      ⟨p.val.proj, OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • p.val.2)⟩ := rfl

/-- Radial compression lies over the identity of the original base. -/
@[simp] theorem bundleBallHomeomorph_proj (p : TotalSpace F E) :
    (bundleBallHomeomorph F E hr p).val.proj = p.proj := rfl

/-- The zero section is fixed by radial compression. -/
@[simp] theorem bundleBallHomeomorph_zeroSection (x : B) :
    (bundleBallHomeomorph F E hr (zeroSection F E x)).val = zeroSection F E x := by
  apply congrArg (TotalSpace.mk x)
  change r • OpenPartialHomeomorph.univUnitBall (0 : E x) = 0
  rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]

/-- The original punctured fibres map exactly to the punctured disk fibres. -/
theorem bundleBallHomeomorph_fiber_eq_zero_iff (p : TotalSpace F E) :
    (bundleBallHomeomorph F E hr p).val.2 = 0 ↔ p.2 = 0 := by
  change r • OpenPartialHomeomorph.univUnitBall p.2 = 0 ↔ p.2 = 0
  simp only [smul_eq_zero, hr.ne', false_or]
  constructor
  · intro h
    exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ p.2) (mem_univ 0)
      (h.trans OpenPartialHomeomorph.univUnitBall_apply_zero.symm)
  · rintro h
    exact (congrArg OpenPartialHomeomorph.univUnitBall h).trans
      OpenPartialHomeomorph.univUnitBall_apply_zero

end Smoothability
