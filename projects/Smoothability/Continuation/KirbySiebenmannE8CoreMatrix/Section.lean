import Continuation.KirbySiebenmannE8Intersection.Adjacent

/-! Sections of the original O(−2) bundle with one double zero at an arbitrary finite base point. -/
noncomputable section
open Set Topology
namespace Smoothability.EightPlumbing
open Kummer

def sectionLeft (c t : ℂ) : ℂ := (starRingEnd ℂ (t - c)) ^ 2 * resolutionSectionLeftFiber t

def sectionRight (c t : ℂ) : ℂ :=
  (1 - starRingEnd ℂ c * starRingEnd ℂ t) ^ 2 * resolutionSectionLeftFiber t

private theorem continuous_sectionLeft (c : ℂ) : Continuous (sectionLeft c) :=
  ((Complex.continuous_conj.comp (continuous_id.sub continuous_const)).pow 2).mul
    continuous_resolutionSectionLeftFiber

private theorem continuous_sectionRight (c : ℂ) : Continuous (sectionRight c) :=
  ((continuous_const.sub (continuous_const.mul Complex.continuous_conj)).pow 2).mul
    continuous_resolutionSectionLeftFiber

private theorem section_transition (c t : ℂ) (ht : t ≠ 0) :
    sectionRight c t⁻¹ = sectionLeft c t * t ^ 2 := by
  have hd := resolutionSectionFiber_transition t⁻¹ (inv_ne_zero ht)
  rw [inv_inv, resolutionSectionRightFiber] at hd
  have hD : resolutionSectionLeftFiber t⁻¹ =
      (starRingEnd ℂ t) ^ 2 * resolutionSectionLeftFiber t * t ^ 2 := by
    rw [hd]
    field_simp
  rw [sectionRight, sectionLeft, hD, map_inv₀, map_sub]
  have hh : starRingEnd ℂ t ≠ 0 := (map_ne_zero _).mpr ht
  field_simp

private def sectionTotal (c : ℂ) : C(Resolution, Resolution) :=
  OpenGluing.desc resolutionTransition
    ⟨fun z => OpenGluing.left resolutionTransition (sectionLeft c z.2, z.2),
      (OpenGluing.left resolutionTransition).continuous.comp
        (((continuous_sectionLeft c).comp continuous_snd).prodMk continuous_snd)⟩
    ⟨fun z => OpenGluing.right resolutionTransition (sectionRight c z.2, z.2),
      (OpenGluing.right resolutionTransition).continuous.comp
        (((continuous_sectionRight c).comp continuous_snd).prodMk continuous_snd)⟩
    (by
      intro z
      apply (OpenGluing.left_eq_right_iff resolutionTransition _ _).mpr
      refine ⟨⟨(sectionLeft c z.val.2, z.val.2), z.property⟩, rfl, ?_⟩
      exact Prod.ext (section_transition c z.val.2 z.property).symm rfl)

def centeredSection (c : ℂ) : C(ProjectiveLine, Resolution) :=
  (sectionTotal c).comp resolutionZeroSection

theorem centeredSection_left (c t : ℂ) : centeredSection c (projectiveLineLeft t) =
    OpenGluing.left resolutionTransition (sectionLeft c t, t) := by
  change sectionTotal c (resolutionZeroSection (projectiveLineLeft t)) = _
  rw [resolutionZeroSection_left]
  exact OpenGluing.desc_left _ _ _ _ _

theorem centeredSection_right (c t : ℂ) : centeredSection c (projectiveLineRight t) =
    OpenGluing.right resolutionTransition (sectionRight c t, t) := by
  change sectionTotal c (resolutionZeroSection (projectiveLineRight t)) = _
  rw [resolutionZeroSection_right]
  exact OpenGluing.desc_right _ _ _ _ _

theorem resolutionBase_centeredSection (c : ℂ) (p : ProjectiveLine) :
    resolutionBase (centeredSection c p) = p := by
  have hm : p ∈ range projectiveLineLeft ∪ range projectiveLineRight := by
    rw [projectiveLine_range_cover]
    trivial
  rcases hm with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [centeredSection_left, resolutionBase_left]
  · rw [centeredSection_right, resolutionBase_right]

theorem centeredSection_zero_iff (c : ℂ) (p : ProjectiveLine) :
    resolutionMap (centeredSection c p) = coneVertex ↔ p = projectiveLineLeft c := by
  by_cases hp : p = projectiveLineRight 0
  · subst p
    rw [centeredSection_right, resolutionMap_right, resolutionMapRight_eq_vertex_iff]
    have hn : projectiveLineRight 0 ≠ projectiveLineLeft c := by
      intro h
      obtain ⟨hc, hx⟩ := (projectiveLineLeft_eq_right_iff c 0).mp h.symm
      exact (inv_ne_zero hc) hx.symm
    simp [sectionRight, resolutionSectionLeftFiber_ne_zero, hn]
  · obtain ⟨t, rfl⟩ : p ∈ range projectiveLineLeft := range_projectiveLineLeft.symm ▸ hp
    rw [centeredSection_left, resolutionMap_left, resolutionMapLeft_eq_vertex_iff]
    simpa [sectionLeft, resolutionSectionLeftFiber_ne_zero, sub_eq_zero,
      projectiveLineLeft_injective.eq_iff] using
      (show starRingEnd ℂ t = starRingEnd ℂ c ↔ t = c from (starRingEnd ℂ).injective.eq_iff)

end Smoothability.EightPlumbing
