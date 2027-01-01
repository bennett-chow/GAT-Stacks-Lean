import Smoothability.Kummer.ResolutionEulerClass
import Smoothability.Kummer.ResolutionSmooth

/-! The compact disk of the original degree-minus-two resolution and its zero section. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer

/-- The complex closed unit disk used for the base and fiber coordinates. -/
abbrev UnitDisk := ↥(closedBall (0 : ℂ) 1)

/-- The compact disk bundle in the two native charts of the degree-minus-two resolution.
On the common unit circle the transition multiplies the fiber by a complex unit. -/
def diskSet : Set Resolution :=
  OpenGluing.left resolutionTransition '' (closedBall 0 1 ×ˢ closedBall 0 1) ∪
    OpenGluing.right resolutionTransition '' (closedBall 0 1 ×ˢ closedBall 0 1)

theorem isCompact_diskSet : IsCompact diskSet := by
  have h := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  exact (h.image (OpenGluing.left resolutionTransition).continuous).union
    (h.image (OpenGluing.right resolutionTransition).continuous)

abbrev DiskBundle := ↥diskSet

instance : CompactSpace DiskBundle := isCompact_iff_compactSpace.mp isCompact_diskSet

private theorem zeroSection_mem (p : ProjectiveLine) : resolutionZeroSection p ∈ diskSet := by
  have he : resolutionMap (resolutionZeroSection p) = coneVertex :=
    (exceptionalProjectiveLineHomeomorph.symm p).property
  rcases exists_resolution_chart_norm_le_one (resolutionZeroSection p) with
    ⟨z, hz, h⟩ | ⟨z, hz, h⟩
  · left
    rw [h] at he
    have hf : z.1 = 0 := by simpa using he
    exact ⟨z, ⟨by simp [hf], mem_closedBall_zero_iff.mpr hz⟩, h.symm⟩
  · right
    rw [h] at he
    have hf : z.1 = 0 := by simpa using he
    exact ⟨z, ⟨by simp [hf], mem_closedBall_zero_iff.mpr hz⟩, h.symm⟩

/-- The whole native exceptional projective line, included in the compact disk bundle. -/
def zeroSection : C(ProjectiveLine, DiskBundle) :=
  ⟨fun p => ⟨resolutionZeroSection p, zeroSection_mem p⟩,
    resolutionZeroSection.continuous.subtype_mk _⟩

/-- Pulling the actual Thom image back through the compact vertex block and then its
zero section gives minus twice the original normalized integral generator. -/
theorem zeroSection_pullback_thom :
    singularModuleCohomologyMap ℤ 2 zeroSection
      (singularModuleCohomologyMap ℤ 2 (ContinuousMap.subtypeVal diskSet)
        resolutionThomAbsoluteClass) = (-2 : ℤ) • projectiveLineCohomologyGenerator := by
  have hf : (ContinuousMap.subtypeVal diskSet).comp zeroSection = resolutionZeroSection := rfl
  change ((singularModuleCohomologyMap ℤ 2 zeroSection).comp
    (singularModuleCohomologyMap ℤ 2 (ContinuousMap.subtypeVal diskSet))) _ = _
  rw [← singularModuleCohomologyMap_comp, hf]
  exact resolutionEulerClass_eq

end Smoothability.EightPlumbing
