import Continuation.KirbySiebenmannE8PlumbingBoundary.Polar
import Continuation.KirbySiebenmannE8PlumbingBoundary.Faces
import Mathlib.Topology.LocalAtTarget

/-! The complement of the compact exposed faces has charts strictly inside the half-space. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing
open Kummer

private def interiorMap (q : RadialFour) : radialHalfSet :=
  ⟨(q.1, (q.2.1, -Real.exp q.2.2)), (neg_neg_of_pos (Real.exp_pos _)).le⟩

private theorem isOpenEmbedding_interiorMap : IsOpenEmbedding interiorMap := by
  let e : ℝ → ℝ := fun z => -Real.exp z
  have he : IsOpenEmbedding e := (Homeomorph.neg ℝ).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  let f := Prod.map (id : ℝ × ℝ → ℝ × ℝ) (Prod.map (id : ℝ → ℝ) e)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap he)
  have hm (q : RadialFour) : f q ∈ radialHalfSet := (interiorMap q).property
  refine ⟨?_, ?_⟩
  · change IsEmbedding (codRestrict f radialHalfSet hm)
    exact hf.isEmbedding.codRestrict _ _
  · have h : range interiorMap = (Subtype.val : radialHalfSet → RadialFour) ⁻¹' range f := by
      ext x
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
        fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
    rw [h]
    exact hf.isOpen_range.preimage continuous_subtype_val

private theorem regular_tube_chart (i : Fin 8) (p : openDiskBundle) (F : C(ℂ × ℂ, Resolution))
    (hF : IsOpenEmbedding F) (z : ℂ × ℂ) (hz : F z = p.val) :
    ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), tube i p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
  let S : Opens (ℂ × ℂ) := ⟨F ⁻¹' (openDiskBundle : Set Resolution),
    openDiskBundle.isOpen.preimage F.continuous⟩
  let r : S → openDiskBundle := (openDiskBundle : Set Resolution).restrictPreimage F
  let t := tube i ∘ r
  have ht : IsOpenEmbedding t := (isOpenEmbedding_tube i).comp (hF.restrictPreimage _)
  let b := Complex.equivRealProdCLM.toHomeomorph.prodCongr Complex.equivRealProdCLM.toHomeomorph
  let u (s : S) := interiorMap (b s.val)
  have hu : IsOpenEmbedding u := isOpenEmbedding_interiorMap.comp
    (b.isOpenEmbedding.comp S.isOpen.isOpenEmbedding_subtypeVal)
  let U : Opens Plumbing := ⟨range t, ht.isOpen_range⟩
  let V : Opens radialHalfSet := ⟨range u, hu.isOpen_range⟩
  let H : S ≃ₜ U := ht.isEmbedding.toHomeomorph
  let G : S ≃ₜ V := hu.isEmbedding.toHomeomorph
  have hzS : z ∈ S := by
    change F z ∈ openDiskBundle
    exact hz.symm ▸ p.property
  refine ⟨U, V, ⟨⟨z, hzS⟩, congrArg (tube i) (Subtype.ext hz)⟩,
    H.symm.trans G, ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := H.surjective y
  rw [Homeomorph.trans_apply, H.symm_apply_apply]
  have ha : t w ∈ openTubeUnion := by
    change t w ∈ ⨆ k : Fin 8, (⟨range (tube k),
      (isOpenEmbedding_tube k).isOpen_range⟩ : Opens Plumbing)
    exact Opens.mem_iSup.mpr ⟨i, ⟨r w, rfl⟩⟩
  exact iff_of_false (fun h => h ha) (ne_of_lt (neg_neg_of_pos (Real.exp_pos _)))

theorem exists_unexposed_halfSpace_chart (p : Plumbing) (hp : p ∉ exposedFaces) :
    ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
  have hm : p ∈ openTubeUnion := not_not.mp hp
  obtain ⟨i, w, rfl⟩ : ∃ i, p ∈ range (tube i) := by simpa [openTubeUnion] using hm
  rcases exists_resolution_chart_norm_le_one w.val with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
  · exact regular_tube_chart i w _ (OpenGluing.isOpenEmbedding_left resolutionTransition) z hz.symm
  · exact regular_tube_chart i w _ (OpenGluing.isOpenEmbedding_right resolutionTransition) z hz.symm

end Smoothability.EightPlumbing
