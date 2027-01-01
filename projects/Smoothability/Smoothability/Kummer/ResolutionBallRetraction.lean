/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Topology
public import Smoothability.Kummer.ResolutionScaleNorm

/-! # The bounded resolution has the homotopy type of its actual exceptional sphere -/

public section
noncomputable section

open Set Topology unitInterval
open scoped ContinuousMap

namespace Smoothability.Kummer

/-- The original fibre contraction stays within the radius bound at every time. -/
theorem resolutionDeformation_mem_ball (t : I) (x : resolutionBall) :
    resolutionScale (1 - (t.1 : ℂ), x.1) ∈ resolutionBall := by
  have hn : ‖1 - (t.1 : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact sub_le_self _ t.property.1
  exact (antipodalNorm_resolutionScale_le _ hn x.1).trans_lt x.property

/-- Retraction of the actual bounded piece onto its actual exceptional fibre. -/
@[expose] def resolutionBallRetraction : C(resolutionBall, ExceptionalFibre) :=
  resolutionRetraction.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The same explicit contraction restricts to a strong deformation retraction of the piece. -/
@[expose] def resolutionBallDeformation :
    ContinuousMap.HomotopyRel (ContinuousMap.id resolutionBall)
      (exceptionalBallInclusion.comp resolutionBallRetraction)
      {x | resolutionMap x.1 = coneVertex} where
  toFun p := ⟨resolutionScale (1 - (p.1.1 : ℂ), p.2.1), resolutionDeformation_mem_ball p.1 p.2⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by apply Subtype.ext; simp
  map_one_left x := by
    apply Subtype.ext
    simp [resolutionBallRetraction, resolutionRetraction, exceptionalBallInclusion]
  prop' t x hx := Subtype.ext (resolutionScale_fix_exceptional _ x.1 hx)

/-- The bounded piece and its included exceptional fibre are homotopy equivalent. -/
@[expose] def resolutionBallExceptionalHomotopyEquiv : resolutionBall ≃ₕ ExceptionalFibre where
  toFun := resolutionBallRetraction
  invFun := exceptionalBallInclusion
  left_inv := ⟨resolutionBallDeformation.toHomotopy.symm⟩
  right_inv := by
    have h : resolutionBallRetraction.comp exceptionalBallInclusion =
        ContinuousMap.id ExceptionalFibre := by
      apply ContinuousMap.ext
      exact resolutionRetraction_exceptional
    rw [h]

/-- Each actual bounded resolution attached to the torus is simply connected. -/
instance resolutionBall_simplyConnectedSpace : SimplyConnectedSpace resolutionBall := by
  let : SimplyConnectedSpace ExceptionalFibre :=
    resolutionExceptionalHomotopyEquiv.symm.simplyConnectedSpace
  exact resolutionBallExceptionalHomotopyEquiv.simplyConnectedSpace

/-- The bounded piece has the actual homotopy type of the projective line. -/
@[expose] def resolutionBallProjectiveHomotopyEquiv : resolutionBall ≃ₕ ProjectiveLine :=
  resolutionBallExceptionalHomotopyEquiv.trans exceptionalProjectiveLineHomeomorph.toHomotopyEquiv

end Smoothability.Kummer
