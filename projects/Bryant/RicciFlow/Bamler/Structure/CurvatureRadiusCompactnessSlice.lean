/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeContent
import RicciFlow.MeasureTheory.Measure.FiniteSuperadditivePacking

/-!
# Finite-volume covering in the original spacetime slice topology

Uniform positive half-radius ball volume gives a finite cover by full-radius
balls. The covering argument uses the extended pseudometric `SliceSpace`, but
only its finite set cover is transferred to the actual slice. Compactness is
proved in the original slice subtype topology from compact ball closures there;
no equality of the two topologies is assumed or used.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace RicciFlow.Geometry.RicciFlowSpacetime
universe u
variable {I : Set ℝ} {M : Type u} [TopologicalSpace M]

private theorem image_ofSliceSpace_eball (𝓢 : RicciFlowSpacetime I M)
    {t : ℝ} (x : 𝓢.SliceSpace t) (a : ℝ) :
    𝓢.ofSliceSpace '' Metric.eball x (ENNReal.ofReal a) =
      𝓢.sliceBall (𝓢.ofSliceSpace x) a := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(𝓢.time_ofSliceSpace z).trans (𝓢.time_ofSliceSpace x).symm, ?_⟩
    simpa only [Metric.mem_eball, edist_sliceSpace, time_ofSliceSpace,
      sliceEDist_comm] using hz
  · rintro ⟨hy, hxy⟩
    let z : 𝓢.SliceSpace t := ⟨y, hy.trans (𝓢.time_ofSliceSpace x)⟩
    refine ⟨z, ?_, rfl⟩
    change 𝓢.sliceEDist t y (𝓢.ofSliceSpace x) < ENNReal.ofReal a
    simpa only [time_ofSliceSpace, sliceEDist_comm] using hxy

/-- Positive uniform half-radius ball volume inside a finite-volume set gives a
finite full-radius ball cover, with centers in the original same-time set. -/
theorem exists_finite_sliceBall_cover_of_sliceVolume_lower_bound (𝓢 : RicciFlowSpacetime I M)
    {t : ℝ} {S U : Set M} {r : ℝ} {m : ℝ≥0∞}
    (hr : 0 < r) (hm : 0 < m) (hS : S ⊆ 𝓢.slice t)
    (hU : 𝓢.sliceVolume t U ≠ ∞)
    (hlower : ∀ x ∈ S, m ≤ 𝓢.sliceVolume t (𝓢.sliceBall x (r / 2)))
    (hsub : ∀ x ∈ S, 𝓢.sliceBall x (r / 2) ⊆ U) :
    ∃ C : Set M, C ⊆ S ∧ C.Finite ∧ S ⊆ ⋃ x ∈ C, 𝓢.sliceBall x r := by
  let f : 𝓢.SliceSpace t → M := 𝓢.ofSliceSpace
  let v : Set (𝓢.SliceSpace t) → ℝ≥0∞ := fun A => 𝓢.sliceVolume t (f '' A)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  have hv : Monotone v := fun _ _ h => 𝓢.sliceVolume_mono (image_mono h)
  have hadd (A B : Set (𝓢.SliceSpace t)) (hd : Disjoint A B) :
      v A + v B ≤ v (A ∪ B) := by
    simpa only [v, image_union] using
      𝓢.sliceVolume_add_le_union (disjoint_image_of_injective hf hd)
  have hfinite : v (f ⁻¹' U) ≠ ∞ :=
    ne_top_of_le_ne_top hU (𝓢.sliceVolume_mono (image_preimage_subset f U))
  have hmass : ∀ x ∈ f ⁻¹' S, m ≤ v (Metric.eball x (ENNReal.ofReal (r / 2))) := by
    intro x hx
    simpa only [v, f, image_ofSliceSpace_eball] using hlower (f x) hx
  have hballs : ∀ x ∈ f ⁻¹' S,
      Metric.eball x (ENNReal.ofReal (r / 2)) ⊆ f ⁻¹' U := by
    intro x hx y hy
    apply hsub (f x) hx
    rw [← image_ofSliceSpace_eball]
    exact mem_image_of_mem f hy
  obtain ⟨C, hCS, hC, hcover⟩ := exists_finite_eball_cover_of_finite_superadditive v hv hadd
    (ENNReal.ofReal_pos.mpr (half_pos hr)) hm hfinite hmass hballs
  refine ⟨f '' C, ?_, hC.image f, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hCS hx
  · intro x hx
    let x' : 𝓢.SliceSpace t := ⟨x, hS hx⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (show x' ∈ f ⁻¹' S from hx))
    refine mem_iUnion₂.mpr ⟨f y, mem_image_of_mem f hy, ?_⟩
    have hradius : (2 : ℝ≥0∞) * ENNReal.ofReal (r / 2) = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hradius] at hxy
    rw [← image_ofSliceSpace_eball]
    exact mem_image_of_mem f hxy

/-- Compact closures of the full-radius balls and a uniform positive volume
floor for half-radius balls force compact closure in the original slice topology. -/
theorem isCompact_closure_slice_of_sliceVolume_lower_bound (𝓢 : RicciFlowSpacetime I M)
    {t : ℝ} {S U : Set M} {r : ℝ} {m : ℝ≥0∞}
    (hr : 0 < r) (hm : 0 < m) (hS : S ⊆ 𝓢.slice t)
    (hU : 𝓢.sliceVolume t U ≠ ∞)
    (hlower : ∀ x ∈ S, m ≤ 𝓢.sliceVolume t (𝓢.sliceBall x (r / 2)))
    (hsub : ∀ x ∈ S, 𝓢.sliceBall x (r / 2) ⊆ U)
    (hcompact : ∀ x ∈ S, IsCompact (closure
      (((↑) : 𝓢.slice t → M) ⁻¹' 𝓢.sliceBall x r))) :
    IsCompact (closure (((↑) : 𝓢.slice t → M) ⁻¹' S)) := by
  obtain ⟨C, hCS, hC, hcover⟩ :=
    𝓢.exists_finite_sliceBall_cover_of_sliceVolume_lower_bound hr hm hS hU hlower hsub
  have hK := hC.isCompact_biUnion (fun x hx => hcompact x (hCS hx))
  apply hK.of_isClosed_subset isClosed_closure
  rw [← hC.closure_biUnion]
  apply closure_mono
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
  exact mem_iUnion₂.mpr ⟨y, hy, hxy⟩

end RicciFlow.Geometry.RicciFlowSpacetime
