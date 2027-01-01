/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Connected
public import Smoothability.Kummer.Reflections
public import Smoothability.Kummer.TorusSmoothLifts
public import Smoothability.Topology.SimplyConnectedDeckPaths

/-! # Reflected paths contract in the actual bounded resolution pieces -/

public section
noncomputable section

open Set Topology Metric CategoryTheory

namespace Smoothability.Kummer

/-- The original regular covering followed by the original inclusion into the resolution. -/
@[expose] def surfaceVectorProjection : C(PuncturedVectorSpace, Surface) :=
  (OpenGluing.left kummerGluing).comp regularVectorProjection

@[simp]
theorem surfaceVectorProjection_reflection (c : singularVectorSet) (z : PuncturedVectorSpace) :
    surfaceVectorProjection (vectorReflection c z) = surfaceVectorProjection z := by
  change OpenGluing.left kummerGluing (regularVectorProjection (vectorReflection c z)) = _
  rw [regularVectorProjection_reflection]
  rfl

/-- The actual antipodal map of the small punctured vector ball. -/
@[expose] def smallVectorNeg : C(SmallPuncturedVectorBall, SmallPuncturedVectorBall) where
  toFun z := ⟨-z.1, by
    constructor
    · simpa only [mem_ball, dist_zero_right, norm_neg] using z.property.1
    · change -z.1 ≠ 0
      exact neg_ne_zero.mpr z.property.2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem smallPuncturedQuotientMap_neg (z : SmallPuncturedVectorBall) :
    smallPuncturedQuotientMap (smallVectorNeg z) = smallPuncturedQuotientMap z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Quotient.sound
  exact (antipodal_orbitRel_iff _ _).mpr (Or.inr rfl)

/-- Translation of the actual local punctured ball to any lift of a singular point. -/
@[expose] def centeredVectorInclusion (c : singularVectorSet) (i : TorusFixedIndex)
    (hc : torusProjection c.1 = torusFixedPoint i) :
    C(SmallPuncturedVectorBall, PuncturedVectorSpace) where
  toFun z := ⟨c.1 + z.1, by
    rw [← preimage_freeTorus]
    apply mem_freeTorus_of_quotient_eq _ (singularRegularChart i (smallPuncturedQuotientMap z))
    rw [freeTorusQuotientInclusion_singularRegularChart]
    change torusQuotientMk (torusProjection (c.1 + z.1)) =
      localTorusQuotientMap i (Quotient.mk _ z.1)
    rw [map_add, hc, localTorusQuotientMap_mk]⟩
  continuous_toFun := by fun_prop

@[simp]
theorem regularVectorProjection_centered (c : singularVectorSet) (i : TorusFixedIndex)
    (hc : torusProjection c.1 = torusFixedPoint i) (z : SmallPuncturedVectorBall) :
    regularVectorProjection (centeredVectorInclusion c i hc z) =
      singularRegularChart i (smallPuncturedQuotientMap z) := by
  apply freeTorusQuotientInclusion_injective
  rw [freeTorusQuotientInclusion_singularRegularChart]
  change torusQuotientMk (torusProjection (c.1 + z.1)) =
    localTorusQuotientMap i (Quotient.mk _ z.1)
  rw [map_add, hc, localTorusQuotientMap_mk]

@[simp]
theorem vectorReflection_centered (c : singularVectorSet) (i : TorusFixedIndex)
    (hc : torusProjection c.1 = torusFixedPoint i) (z : SmallPuncturedVectorBall) :
    vectorReflection c (centeredVectorInclusion c i hc z) =
      centeredVectorInclusion c i hc (smallVectorNeg z) := by
  apply Subtype.ext
  change 2 • c.1 - (c.1 + z.1) = c.1 + -z.1
  abel

/-- The actual local lift into a bounded resolution, retaining its original blowdown inverse. -/
@[expose] def smallResolutionLift : C(SmallPuncturedVectorBall, resolutionBall) :=
  ⟨fun z => (resolutionBallRegularHomeomorph.symm (smallPuncturedQuotientMap z)).1,
    continuous_subtype_val.comp
      (resolutionBallRegularHomeomorph.symm.continuous.comp smallPuncturedQuotientMap.continuous)⟩

@[simp]
theorem smallResolutionLift_neg (z : SmallPuncturedVectorBall) :
    smallResolutionLift (smallVectorNeg z) = smallResolutionLift z := by
  change (resolutionBallRegularHomeomorph.symm
    (smallPuncturedQuotientMap (smallVectorNeg z))).1 = _
  rw [smallPuncturedQuotientMap_neg]
  rfl

/-- The original inclusion of one bounded resolution piece. -/
@[expose] def resolutionPieceInclusion (i : TorusFixedIndex) : C(resolutionBall, Surface) :=
  ⟨fun x => OpenGluing.right kummerGluing ⟨i, x⟩,
    (OpenGluing.right kummerGluing).continuous.comp continuous_sigmaMk⟩

/-- The centered punctured chart factors through the actual attached simply connected piece. -/
theorem surfaceVectorProjection_centered_factor (c : singularVectorSet) (i : TorusFixedIndex)
    (hc : torusProjection c.1 = torusFixedPoint i) :
    surfaceVectorProjection.comp (centeredVectorInclusion c i hc) =
      (resolutionPieceInclusion i).comp smallResolutionLift := by
  ext z
  change OpenGluing.left kummerGluing
    (regularVectorProjection (centeredVectorInclusion c i hc z)) = _
  rw [regularVectorProjection_centered]
  have h := surface_left_attachment i
    (resolutionBallRegularHomeomorph.symm (smallPuncturedQuotientMap z))
  simpa only [resolutionAttachment, resolutionPieceInclusion, smallResolutionLift,
    ContinuousMap.coe_mk, ContinuousMap.comp_apply, Homeomorph.apply_symm_apply] using h

/-- Near each singular lift, the reflected path becomes trivial because its
image lies in the actual simply connected bounded resolution. -/
theorem exists_local_reflection_trivial (c : singularVectorSet) :
    ∃ u : PuncturedVectorSpace,
      surfaceVectorProjection.pathClass u (vectorReflection c u) ≍
        𝟙 (FundamentalGroupoid.mk (surfaceVectorProjection u)) := by
  obtain ⟨i, hi⟩ := c.property
  let g := centeredVectorInclusion c i hi.symm
  let h := resolutionPieceInclusion i
  let k := smallResolutionLift
  let v : SmallPuncturedVectorBall := Classical.choice inferInstance
  let w := smallVectorNeg v
  have hr : vectorReflection c (g v) = g w := vectorReflection_centered c i hi.symm v
  have hk : k w = k v := smallResolutionLift_neg v
  have he : surfaceVectorProjection.comp g = h.comp k :=
    surfaceVectorProjection_centered_factor c i hi.symm
  have hlocal := ContinuousMap.pathClass_heq he (x := v) rfl (y := w) rfl
  have hcomp := h.pathClass_comp k v w
  have hkpc := ContinuousMap.pathClass_heq (f := h) rfl (x := k v) rfl hk
  have hkself := h.pathClass_self (k v)
  have hlocal' := hlocal.trans ((heq_of_eq hcomp).trans
    (hkpc.trans (heq_of_eq hkself)))
  have hpc := ContinuousMap.pathClass_heq (f := surfaceVectorProjection) rfl
    (x := g v) rfl hr
  have hbase : surfaceVectorProjection (g v) = h (k v) :=
    congrArg (fun f : C(SmallPuncturedVectorBall, Surface) => f v) he
  have hid : 𝟙 (FundamentalGroupoid.mk (h (k v))) ≍
      𝟙 (FundamentalGroupoid.mk (surfaceVectorProjection (g v))) := by
    rw [← hbase]
  refine ⟨g v, hpc.trans ?_⟩
  exact (heq_of_eq (surfaceVectorProjection.pathClass_comp g v w).symm).trans
    (hlocal'.trans hid)

/-- Every path to a reflected endpoint becomes trivial in the resolved surface.
This is a statement in the actual fundamental groupoid, with basepoint conjugations retained. -/
theorem surfaceVector_pathClass_reflection (c : singularVectorSet) (z : PuncturedVectorSpace) :
    surfaceVectorProjection.pathClass z (vectorReflection c z) ≍
      𝟙 (FundamentalGroupoid.mk (surfaceVectorProjection z)) := by
  obtain ⟨u, hu⟩ := exists_local_reflection_trivial c
  let r : C(PuncturedVectorSpace, PuncturedVectorSpace) :=
    ⟨vectorReflection c, (vectorReflection c).continuous⟩
  have hr : surfaceVectorProjection.comp r = surfaceVectorProjection := by
    ext x
    exact surfaceVectorProjection_reflection c x
  exact pathClass_deck_trivial_of_one surfaceVectorProjection r hr u hu z

end Smoothability.Kummer
