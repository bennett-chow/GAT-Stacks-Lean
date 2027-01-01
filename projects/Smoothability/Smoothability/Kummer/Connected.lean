/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionBallRetraction
public import Smoothability.Kummer.RegularCovering

/-! # Path connectivity of the actual attachments and resolved carrier -/

public section
noncomputable section

open Set Topology Metric

namespace Smoothability.Kummer

/-- The vector-space punctured ball used in the actual singularity charts. -/
abbrev SmallPuncturedVectorBall := ↥(ball (0 : ℂ × ℂ) (1 / 4) \ {0})

instance smallPuncturedVectorBall_simplyConnectedSpace :
    SimplyConnectedSpace SmallPuncturedVectorBall :=
  isSimplyConnected_ball_sdiff_singleton
    (by norm_num [← Module.finrank_eq_rank, Module.finrank_prod]) 0 (by norm_num)

/-- The actual orbit projection from the punctured vector ball onto the punctured model ball. -/
@[expose] def smallPuncturedQuotientMap : C(SmallPuncturedVectorBall, singularModelRegular) where
  toFun z := ⟨⟨Quotient.mk _ z.1, by
    change antipodalNorm (Quotient.mk _ z.1) < 1 / 4
    simpa only [antipodalNorm_mk, mem_ball, dist_zero_right] using z.property.1⟩, by
    intro h
    rcases (antipodal_orbitRel_iff z.1 0).mp (Quotient.exact h) with hz | hz
    · exact z.property.2 hz
    · apply z.property.2
      change z.1 = 0
      simpa only [neg_zero] using hz⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_quotient_mk'.comp continuous_subtype_val

theorem smallPuncturedQuotientMap_surjective : Function.Surjective smallPuncturedQuotientMap := by
  intro q
  obtain ⟨z, hz⟩ := Quotient.mk_surjective q.1.1
  have hsmall : z ∈ ball (0 : ℂ × ℂ) (1 / 4) := by
    have h := q.1.property
    change antipodalNorm q.1.1 < 1 / 4 at h
    rw [← hz, antipodalNorm_mk] at h
    simpa only [mem_ball, dist_zero_right] using h
  have hne : z ≠ 0 := by
    intro h
    apply q.property
    rw [← hz, h]
    rfl
  exact ⟨⟨z, hsmall, hne⟩, Subtype.ext (Subtype.ext hz)⟩

instance singularModelRegular_pathConnectedSpace : PathConnectedSpace singularModelRegular :=
  smallPuncturedQuotientMap_surjective.pathConnectedSpace smallPuncturedQuotientMap.continuous

/-- Each overlap used in the sixteen-piece gluing is path connected. -/
instance resolutionBallRegular_pathConnectedSpace : PathConnectedSpace resolutionBallRegular :=
  resolutionBallRegularHomeomorph.symm.pathConnectedSpace

@[simp]
theorem surface_left_attachment (i : TorusFixedIndex) (x : resolutionBallRegular) :
    OpenGluing.left kummerGluing (resolutionAttachment ⟨i, x⟩) =
      OpenGluing.right kummerGluing ⟨i, x.1⟩ := by
  have h := OpenGluing.left_overlap kummerGluing (attachmentHomeomorph ⟨i, x⟩)
  rw [kummerGluing_attachment] at h
  exact h

/-- All actual resolution pieces are joined to the original regular quotient. -/
instance surface_pathConnectedSpace : PathConnectedSpace Surface := by
  let q : FreeTorusQuotient := Classical.choice inferInstance
  let a : resolutionBallRegular := Classical.choice inferInstance
  apply pathConnectedSpace_iff_eq.mpr
  refine ⟨OpenGluing.left kummerGluing q, Set.eq_univ_of_forall fun x => ?_⟩
  change Joined (OpenGluing.left kummerGluing q) x
  have hx : x ∈ range (OpenGluing.left kummerGluing) ∪
      range (OpenGluing.right kummerGluing) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨y, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
  · exact (PathConnectedSpace.joined q y).map (OpenGluing.left kummerGluing).continuous
  · have hqa := (PathConnectedSpace.joined q (resolutionAttachment ⟨i, a⟩)).map
      (OpenGluing.left kummerGluing).continuous
    rw [surface_left_attachment] at hqa
    exact hqa.trans ((PathConnectedSpace.joined a.1 y).map
      ((OpenGluing.right kummerGluing).continuous.comp continuous_sigmaMk))

end Smoothability.Kummer
