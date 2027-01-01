import Continuation.KirbySiebenmannE8PlumbingBoundary.Norm

/-! Normalized complex fiber coordinates on the original compact negative-two disk bundle. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer

private theorem continuous_chartRadius : Continuous chartRadius :=
  continuous_const.max (continuous_norm.pow 2)

/-- Divide the fiber coordinate by the true chart radius; this corrects the varying
shape of the original disk over bases beyond the equator in either native affine chart. -/
def normalizeFiber : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := ((chartRadius z.2)⁻¹ • z.1, z.2)
  invFun z := (chartRadius z.2 • z.1, z.2)
  left_inv := by
    rintro ⟨s, t⟩
    change (chartRadius t • (chartRadius t)⁻¹ • s, t) = _
    rw [smul_smul, mul_inv_cancel₀ (chartRadius_pos t).ne', one_smul]
  right_inv := by
    rintro ⟨s, t⟩
    change ((chartRadius t)⁻¹ • chartRadius t • s, t) = _
    rw [smul_smul, inv_mul_cancel₀ (chartRadius_pos t).ne', one_smul]
  continuous_toFun := ((continuous_chartRadius.comp continuous_snd).inv₀
    (fun p => (chartRadius_pos p.2).ne') |>.smul continuous_fst).prodMk continuous_snd
  continuous_invFun := ((continuous_chartRadius.comp continuous_snd).smul
    continuous_fst).prodMk continuous_snd

private theorem scaled_norm (z : ℂ × ℂ) :
    ‖(normalizeFiber z).1‖ * chartRadius (normalizeFiber z).2 = ‖z.1‖ := by
  change ‖(chartRadius z.2)⁻¹ • z.1‖ * chartRadius z.2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (chartRadius_pos _))]
  field_simp [(chartRadius_pos z.2).ne']

/-- The disk is covered by genuine open resolution charts in which the original blowdown
norm equals the Euclidean norm of the first complex coordinate, throughout the whole chart. -/
theorem exists_normalized_block_chart (x : DiskBundle) :
    ∃ F : C(ℂ × ℂ, Resolution), IsOpenEmbedding F ∧ x.val ∈ range F ∧
      ∀ z, ‖(resolutionMap (F z)).val‖ = ‖z.1‖ := by
  have aux (f : C(ℂ × ℂ, Resolution)) (hf : IsOpenEmbedding f) (hm : x.val ∈ range f)
      (h : ∀ z : ℂ × ℂ, ‖(resolutionMap (f z)).val‖ = ‖z.1‖ * chartRadius z.2) :
      ∃ F : C(ℂ × ℂ, Resolution), IsOpenEmbedding F ∧ x.val ∈ range F ∧
        ∀ z, ‖(resolutionMap (F z)).val‖ = ‖z.1‖ := by
    obtain ⟨w, hw⟩ := hm
    refine ⟨f.comp (ContinuousMap.ofClass normalizeFiber), hf.comp normalizeFiber.isOpenEmbedding,
      ⟨normalizeFiber.symm w, ?_⟩, fun z => (h (normalizeFiber z)).trans (scaled_norm z)⟩
    exact (congrArg f (normalizeFiber.apply_symm_apply w)).trans hw
  rcases x.property with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
  · exact aux (OpenGluing.left resolutionTransition) (OpenGluing.isOpenEmbedding_left _)
      ⟨z, hz⟩ (fun z => norm_blowdown_left z.1 z.2)
  · exact aux (OpenGluing.right resolutionTransition) (OpenGluing.isOpenEmbedding_right _)
      ⟨z, hz⟩ (fun z => norm_blowdown_right z.1 z.2)

/-- Complex product model of a closed fiber disk over the entire affine base chart. -/
def planeDisk : Set (ℂ × ℂ) := {z | ‖z.1‖ ≤ 1}

def blockDiskChart (F : C(ℂ × ℂ, Resolution))
    (h : ∀ z, ‖(resolutionMap (F z)).val‖ = ‖z.1‖) : C(planeDisk, DiskBundle) where
  toFun z := ⟨F z.val, (mem_diskSet_iff_blowdown _).mpr ((h z.val).symm ▸ z.property)⟩
  continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk _

theorem range_blockDiskChart (F : C(ℂ × ℂ, Resolution))
    (h : ∀ z, ‖(resolutionMap (F z)).val‖ = ‖z.1‖) :
    range (blockDiskChart F h) = (Subtype.val : DiskBundle → Resolution) ⁻¹' range F := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩
  · rintro ⟨z, hz⟩
    have hm := (mem_diskSet_iff_blowdown x.val).mp x.property
    rw [← hz, h] at hm
    exact ⟨⟨z, hm⟩, Subtype.ext hz⟩

theorem isOpenEmbedding_blockDiskChart (F : C(ℂ × ℂ, Resolution)) (hf : IsOpenEmbedding F)
    (h : ∀ z, ‖(resolutionMap (F z)).val‖ = ‖z.1‖) : IsOpenEmbedding (blockDiskChart F h) := by
  refine ⟨?_, ?_⟩
  · have hm (z : planeDisk) : (F ∘ Subtype.val) z ∈ diskSet := (blockDiskChart F h z).property
    change IsEmbedding (codRestrict (F ∘ Subtype.val) diskSet hm)
    exact (hf.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ _
  · rw [range_blockDiskChart]
    exact hf.isOpen_range.preimage continuous_subtype_val

end Smoothability.EightPlumbing
