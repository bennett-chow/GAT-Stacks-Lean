import Continuation.KirbySiebenmannE8PlumbingBoundary.Atlas

/-! Induced closed three-manifold charts and an explicit point on the actual edge seam. -/
noncomputable section
open Set Topology TopologicalSpace Metric
namespace Smoothability.EightPlumbing
open TauCeti

abbrev FaceThree := (ℝ × ℝ) × ℝ

private def boundaryPlane : Set radialHalfSet := {w | w.val.2.2 = 0}

private def boundaryPlaneCoordinates : boundaryPlane ≃ₜ FaceThree where
  toFun q := (q.val.val.1, q.val.val.2.1)
  invFun z := ⟨⟨(z.1, (z.2, 0)), show (0 : ℝ) ≤ 0 from le_rfl⟩, rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl q.property.symm)
  right_inv _ := rfl
  continuous_toFun := by
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := ((continuous_fst.prodMk
    (continuous_snd.prodMk continuous_const)).subtype_mk _).subtype_mk _

private theorem exists_face_chart (x : exposedFaces) :
    ∃ f : OpenPartialHomeomorph exposedFaces FaceThree, x ∈ f.source := by
  obtain ⟨f, hx, hf⟩ := exists_plumbing_boundary_chart x.val
  have h : f.IsImage exposedFaces boundaryPlane := fun y hy => (hf y hy).symm
  let U := relativeOpen exposedFaces f.source f.open_source
  let V := relativeOpen boundaryPlane f.target f.open_target
  let E : U ≃ₜ V := relativeChart f h
  let t (z : V) := boundaryPlaneCoordinates z.val
  have ht : IsOpenEmbedding t :=
    boundaryPlaneCoordinates.isOpenEmbedding.comp V.isOpen.isOpenEmbedding_subtypeVal
  let O : Opens FaceThree := ⟨range t, ht.isOpen_range⟩
  let H : V ≃ₜ O := ht.isEmbedding.toHomeomorph
  obtain ⟨c, hc, _⟩ := plumbing_chart_of_opens U O (E.trans H) x hx
  exact ⟨c, hc.symm ▸ hx⟩

/-- The actual exposed face locus is covered by open Euclidean three-dimensional charts. -/
@[instance_reducible] def exposedFacesChartedSpace : ChartedSpace FaceThree exposedFaces where
  chartAt x := (exists_face_chart x).choose
  mem_chart_source x := (exists_face_chart x).choose_spec
  atlas := range fun x => (exists_face_chart x).choose
  chart_mem_atlas x := ⟨x, rfl⟩

/-- A point on both original unit circles of the 2–7 seam. -/
def branchSeamPoint : Plumbing :=
  let w : UnitDisk := ⟨1, mem_closedBall_zero_iff.mpr (by simp)⟩
  let a : e8Plumbing.toSimpleGraph.Adj 2 7 := (e8Plumbing_adj _ _).mpr (by decide)
  (edgeLeft a (unitToCollar w, w)).val

theorem branchSeamPoint_mem_exposedFaces : branchSeamPoint ∈ exposedFaces := by
  let w : UnitDisk := ⟨1, mem_closedBall_zero_iff.mpr (by simp)⟩
  let a : e8Plumbing.toSimpleGraph.Adj 2 7 := (e8Plumbing_adj _ _).mpr (by decide)
  apply (mem_exposedFaces_iff_edgeHeight_zero a (edgeLeft a (unitToCollar w, w))).mpr
  rw [edgeCoordinates_left]
  change min (‖(1 : ℂ)‖ - 1) (‖(1 : ℂ)‖ - 1) = 0
  simp

end Smoothability.EightPlumbing
