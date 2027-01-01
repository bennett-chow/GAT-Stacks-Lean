/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalProjectiveLine

/-! # An explicit section of the original resolution projection

The section has a single zero. In the right chart its fibre coordinate is conjugate square
multiplied by a positive real function. This constructs the section; no Euler-index theorem
or numerical intersection evaluation is asserted here.
-/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The nonvanishing fibre coordinate on the left affine chart. -/
@[expose] def resolutionSectionLeftFiber (t : ℂ) : ℂ :=
  ((1 + Complex.normSq t : ℝ) : ℂ)⁻¹ ^ 2

/-- The right affine fibre coordinate, with its unique zero at the origin. -/
@[expose] def resolutionSectionRightFiber (t : ℂ) : ℂ :=
  (starRingEnd ℂ t) ^ 2 * resolutionSectionLeftFiber t

private theorem sectionDenominator_ne_zero (t : ℂ) :
    ((1 + Complex.normSq t : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg t)))

theorem continuous_resolutionSectionLeftFiber : Continuous resolutionSectionLeftFiber := by
  unfold resolutionSectionLeftFiber
  exact ((Complex.continuous_ofReal.comp (continuous_const.add Complex.continuous_normSq)).inv₀
    sectionDenominator_ne_zero).pow 2

theorem continuous_resolutionSectionRightFiber : Continuous resolutionSectionRightFiber := by
  exact (Complex.continuous_conj.pow 2).mul continuous_resolutionSectionLeftFiber

theorem resolutionSectionLeftFiber_ne_zero (t : ℂ) : resolutionSectionLeftFiber t ≠ 0 :=
  pow_ne_zero _ (inv_ne_zero (sectionDenominator_ne_zero t))

@[simp]
theorem resolutionSectionRightFiber_eq_zero (t : ℂ) :
    resolutionSectionRightFiber t = 0 ↔ t = 0 := by
  simp [resolutionSectionRightFiber, resolutionSectionLeftFiber_ne_zero]

/-- The fibre coordinates obey the actual degree-minus-two chart relation. -/
theorem resolutionSectionFiber_transition (t : ℂ) (ht : t ≠ 0) :
    resolutionSectionRightFiber t⁻¹ = resolutionSectionLeftFiber t * t ^ 2 := by
  have hn : (Complex.normSq t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp ht)
  have hc : starRingEnd ℂ t ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ht
  simp only [resolutionSectionRightFiber, resolutionSectionLeftFiber,
    map_inv₀, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv]
  rw [← Complex.mul_conj t]
  have hd : 1 + t * starRingEnd ℂ t ≠ 0 := by
    simpa only [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add]
      using sectionDenominator_ne_zero t
  field_simp [ht, hc, hd]
  ring

/-- The section coordinates descend through the original resolution quotient. -/
@[expose] def resolutionSectionOnTotal : C(Resolution, Resolution) :=
  OpenGluing.desc resolutionTransition
    ⟨fun z => OpenGluing.left resolutionTransition (resolutionSectionLeftFiber z.2, z.2),
      (OpenGluing.left resolutionTransition).continuous.comp
        ((continuous_resolutionSectionLeftFiber.comp continuous_snd).prodMk continuous_snd)⟩
    ⟨fun z => OpenGluing.right resolutionTransition (resolutionSectionRightFiber z.2, z.2),
      (OpenGluing.right resolutionTransition).continuous.comp
        ((continuous_resolutionSectionRightFiber.comp continuous_snd).prodMk continuous_snd)⟩
    (by
      intro z
      apply (OpenGluing.left_eq_right_iff resolutionTransition _ _).mpr
      refine ⟨⟨(resolutionSectionLeftFiber z.1.2, z.1.2), z.property⟩, rfl, ?_⟩
      exact Prod.ext (resolutionSectionFiber_transition z.1.2 z.property).symm rfl)

@[simp]
theorem resolutionSectionOnTotal_left (z : ℂ × ℂ) :
    resolutionSectionOnTotal (OpenGluing.left resolutionTransition z) =
      OpenGluing.left resolutionTransition (resolutionSectionLeftFiber z.2, z.2) :=
  OpenGluing.desc_left _ _ _ _ z

@[simp]
theorem resolutionSectionOnTotal_right (z : ℂ × ℂ) :
    resolutionSectionOnTotal (OpenGluing.right resolutionTransition z) =
      OpenGluing.right resolutionTransition (resolutionSectionRightFiber z.2, z.2) :=
  OpenGluing.desc_right _ _ _ _ z

/-- The constructed map preserves the original base projection. -/
theorem resolutionBase_sectionOnTotal (x : Resolution) :
    resolutionBase (resolutionSectionOnTotal x) = resolutionBase x := by
  have hx : x ∈ range (OpenGluing.left resolutionTransition) ∪
      range (OpenGluing.right resolutionTransition) := by
    rw [OpenGluing.range_left_union_range_right]
    trivial
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp

/-- A continuous section of the original projection to the actual projective line. -/
@[expose] def resolutionSection : C(ProjectiveLine, Resolution) :=
  resolutionSectionOnTotal.comp
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(ExceptionalFibre, Resolution)).comp
      (ContinuousMap.ofClass exceptionalProjectiveLineHomeomorph.symm))

/-- The section is tied to the original base map, not an arbitrary projection. -/
@[simp]
theorem resolutionBase_section (p : ProjectiveLine) :
    resolutionBase (resolutionSection p) = p := by
  change resolutionBase (resolutionSectionOnTotal
    (exceptionalProjectiveLineHomeomorph.symm p).val) = p
  rw [resolutionBase_sectionOnTotal]
  exact exceptionalProjectiveLineHomeomorph.apply_symm_apply p

/-- The actual section has the prescribed left-chart coordinates. -/
@[simp]
theorem resolutionSection_left (t : ℂ) :
    resolutionSection (projectiveLineLeft t) =
      OpenGluing.left resolutionTransition (resolutionSectionLeftFiber t, t) := by
  have h := exceptionalProjectiveLineHomeomorph.symm_apply_apply
    (⟨OpenGluing.left resolutionTransition (0, t), by simp⟩ : ExceptionalFibre)
  simp only [exceptionalProjectiveLineHomeomorph_apply, resolutionBase_left] at h
  change resolutionSectionOnTotal
    (exceptionalProjectiveLineHomeomorph.symm (projectiveLineLeft t)).val = _
  rw [h, resolutionSectionOnTotal_left]

/-- The actual section has the prescribed right-chart coordinates. -/
@[simp]
theorem resolutionSection_right (t : ℂ) :
    resolutionSection (projectiveLineRight t) =
      OpenGluing.right resolutionTransition (resolutionSectionRightFiber t, t) := by
  have h := exceptionalProjectiveLineHomeomorph.symm_apply_apply
    (⟨OpenGluing.right resolutionTransition (0, t), by simp⟩ : ExceptionalFibre)
  simp only [exceptionalProjectiveLineHomeomorph_apply, resolutionBase_right] at h
  change resolutionSectionOnTotal
    (exceptionalProjectiveLineHomeomorph.symm (projectiveLineRight t)).val = _
  rw [h, resolutionSectionOnTotal_right]

/-- The section has no zero on the left affine chart. -/
theorem resolutionSection_left_nonzero (t : ℂ) :
    resolutionMap (resolutionSection (projectiveLineLeft t)) ≠ coneVertex := by
  intro h
  rw [resolutionSection_left, resolutionMap_left] at h
  exact resolutionSectionLeftFiber_ne_zero t (congrArg (fun q : QuadricCone => q.val.1) h)

/-- In the right chart the only zero occurs at the original affine origin. -/
theorem resolutionSection_right_zero_iff (t : ℂ) :
    resolutionMap (resolutionSection (projectiveLineRight t)) = coneVertex ↔ t = 0 := by
  constructor
  · intro h
    rw [resolutionSection_right, resolutionMap_right] at h
    exact (resolutionSectionRightFiber_eq_zero t).mp
      (congrArg (fun q : QuadricCone => q.val.2.2) h)
  · rintro rfl
    simp [resolutionSectionRightFiber]

/-- The continuous section has exactly one zero on the actual projective line. -/
theorem resolutionSection_zero_iff (p : ProjectiveLine) :
    resolutionMap (resolutionSection p) = coneVertex ↔ p = projectiveLineRight 0 := by
  have hp : p ∈ range projectiveLineLeft ∪ range projectiveLineRight := by
    rw [projectiveLine_range_cover]
    trivial
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · constructor
    · intro h
      exact False.elim (resolutionSection_left_nonzero t h)
    · intro h
      obtain ⟨ht, hi⟩ := (projectiveLineLeft_eq_right_iff t 0).mp h
      exact False.elim (ht (inv_eq_zero.mp hi.symm))
  · rw [resolutionSection_right_zero_iff]
    exact projectiveLineRight_injective.eq_iff.symm

/-- The local fibre expression is conjugate square times a strictly positive factor.
This records the input for a later local-index calculation, not that calculation itself. -/
theorem resolutionSectionRightFiber_positive_factor (t : ℂ) :
    ∃ a : ℝ, 0 < a ∧ resolutionSectionRightFiber t = (a : ℂ) * (starRingEnd ℂ t) ^ 2 := by
  refine ⟨(1 + Complex.normSq t)⁻¹ ^ 2, ?_, ?_⟩
  · exact sq_pos_of_pos (inv_pos.mpr
      (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg t)))
  · simp only [resolutionSectionRightFiber, resolutionSectionLeftFiber,
      Complex.ofReal_pow, Complex.ofReal_inv]
    ring

end Smoothability.Kummer
