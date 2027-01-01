import Continuation.KirbySiebenmannE8PlumbingBoundary.Seam
import Continuation.KirbySiebenmannE8PlumbingBoundary.Polar
import Continuation.KirbySiebenmannE8PlumbingBoundary.Relative

/-! Half-space charts in the actual compact quotient around its exposed edge seams. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing
open TauCeti

/-- Every exposed point of a whole enlarged plumbing overlap has an open neighborhood
in the original compact quotient homeomorphic to an open set of a real closed half-space.
The intersection with the actual exposed face goes exactly to its boundary plane. -/
theorem exists_edge_halfSpace_chart {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (x : Overlap i j) (hx : x.val ∈ exposedFaces) :
    ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), x.val ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
  let p := edgeCoordinates a x
  have hzero := (mem_exposedFaces_iff_edgeHeight_zero a x).mp hx
  have hface : (‖(p.val.1 : ℂ)‖ - 1 = 0 ∧ 0 ≤ ‖(p.val.2 : ℂ)‖ - 1) ∨
      (‖(p.val.2 : ℂ)‖ - 1 = 0 ∧ 0 ≤ ‖(p.val.1 : ℂ)‖ - 1) :=
    (radialCorner_face _ _).mp hzero
  have hn : (p.val.1 : ℂ) ≠ 0 ∧ (p.val.2 : ℂ) ≠ 0 := by
    rcases hface with h | h <;> constructor <;> intro hh <;> simp [hh] at h <;> linarith
  obtain ⟨f, hf, hf'⟩ := exists_collar_polar p.val.1 hn.1
  obtain ⟨g, hg, hg'⟩ := exists_collar_polar p.val.2 hn.2
  let c := straightenedPolar f g
  let S := relativeOpen edgeCrossSet c.source c.open_source
  let V := relativeOpen radialHalfSet c.target c.open_target
  let E : S ≃ₜ V := relativeChart c (straightenedPolar_isImage f g hf' hg')
  let t (w : S) := ((edgeCoordinates a).symm w.val).val
  have ht : IsOpenEmbedding t :=
    ((enlargedBlock i ⊓ enlargedBlock j : Opens Plumbing).isOpen.isOpenEmbedding_subtypeVal).comp
      ((edgeCoordinates a).symm.isOpenEmbedding.comp S.isOpen.isOpenEmbedding_subtypeVal)
  let U : Opens Plumbing := ⟨range t, ht.isOpen_range⟩
  let H : S ≃ₜ U := ht.isEmbedding.toHomeomorph
  have hp : p ∈ S := ⟨hf, hg⟩
  refine ⟨U, V, ⟨⟨p, hp⟩, congrArg Subtype.val ((edgeCoordinates a).symm_apply_apply x)⟩,
    H.symm.trans E, ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := H.surjective y
  rw [Homeomorph.trans_apply, H.symm_apply_apply]
  have he : (E w).val.val.2.2 = edgeHeight w.val := straightenedPolar_height f g hf' hg' w.val.val
  rw [he]
  have hz := mem_exposedFaces_iff_edgeHeight_zero a ((edgeCoordinates a).symm w.val)
  rwa [Homeomorph.apply_symm_apply] at hz

end Smoothability.EightPlumbing
