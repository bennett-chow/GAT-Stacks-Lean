import Continuation.KirbySiebenmannE8PlumbingBoundary.SingleBlock
import Continuation.KirbySiebenmannE8PlumbingBoundary.DiskPolar
import Continuation.KirbySiebenmannE8PlumbingBoundary.HalfChart
import Mathlib.Topology.LocalAtTarget

/-! Half-space charts carrying the entire exposed locus to their coordinate boundary planes. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing
open Kummer

private theorem single_half_chart (i : Fin 8) (x : singleBlockPreimage i)
    (hx : block i x.val ∈ exposedFaces) :
    ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), block i x.val ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
  obtain ⟨F, hF, hm, hn⟩ := exists_normalized_block_chart x.val
  let B := blockDiskChart F hn
  have hB : IsOpenEmbedding B := isOpenEmbedding_blockDiskChart F hF hn
  obtain ⟨z, hz⟩ : x.val ∈ range B := (range_blockDiskChart F hn).symm ▸ hm
  have hnorm : ‖z.val.1‖ = 1 := (hn z.val).symm.trans
    ((congrArg (fun w : DiskBundle => ‖(resolutionMap w.val).val‖) hz).trans
      ((singleBlock_exposed_iff i x).mp hx))
  obtain ⟨D, V, hzD, E, hE⟩ := exists_planeDisk_halfChart z hnorm
  let t (w : D) := B w.val
  have ht : IsOpenEmbedding t := hB.comp D.isOpen.isOpenEmbedding_subtypeVal
  let W : Opens D := ⟨t ⁻¹' (singleBlockPreimage i : Set DiskBundle),
    (singleBlockPreimage i).isOpen.preimage ht.continuous⟩
  let r : W → singleBlockPreimage i := (singleBlockPreimage i : Set DiskBundle).restrictPreimage t
  let v (w : W) := ((singleBlockHomeomorph i) (r w)).val
  let u (w : W) := (E w.val).val
  have hv : IsOpenEmbedding v :=
    (singleBlockSite i).isOpen.isOpenEmbedding_subtypeVal.comp
      ((singleBlockHomeomorph i).isOpenEmbedding.comp (ht.restrictPreimage _))
  have hu : IsOpenEmbedding u := V.isOpen.isOpenEmbedding_subtypeVal.comp
    (E.isOpenEmbedding.comp W.isOpen.isOpenEmbedding_subtypeVal)
  let U' : Opens Plumbing := ⟨range v, hv.isOpen_range⟩
  let V' : Opens radialHalfSet := ⟨range u, hu.isOpen_range⟩
  let H : W ≃ₜ U' := hv.isEmbedding.toHomeomorph
  let G : W ≃ₜ V' := hu.isEmbedding.toHomeomorph
  have hzW : (⟨z, hzD⟩ : D) ∈ W := by
    change B z ∈ singleBlockPreimage i
    exact hz.symm ▸ x.property
  refine ⟨U', V', ⟨⟨⟨z, hzD⟩, hzW⟩, congrArg (block i) hz⟩, H.symm.trans G, ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := H.surjective y
  rw [Homeomorph.trans_apply, H.symm_apply_apply]
  change block i (r w).val ∈ exposedFaces ↔ (E w.val).val.val.2.2 = 0
  rw [singleBlock_exposed_iff, hE, sub_eq_zero]
  exact (congrArg (fun k : ℝ => k = 1) (hn w.val.val.val)).to_iff

/-- At every exposed point there is a genuine open chart to the closed four-dimensional
half-space, under which the original exposed locus is exactly the boundary hyperplane. -/
theorem exists_exposed_halfSpace_chart (p : Plumbing) (hp : p ∈ exposedFaces) :
    ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
  rcases singleBlock_or_edge p with ⟨i, hi⟩ | ⟨i, j, a, hi, hj⟩
  · obtain ⟨x, hx⟩ := (singleBlockHomeomorph i).surjective ⟨p, hi⟩
    have he : block i x.val = p := congrArg Subtype.val hx
    exact he ▸ single_half_chart i x (he.symm ▸ hp)
  · exact exists_edge_halfSpace_chart a ⟨p, hi, hj⟩ hp

end Smoothability.EightPlumbing
