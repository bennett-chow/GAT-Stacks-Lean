import Continuation.KirbySiebenmannE8PlumbingBoundary.Sides

/-! An actual homeomorphism at every full plumbing overlap, including its closed seams. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open TauCeti

private abbrev geometric {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :=
  twoSideMap (edgeLeft a) (edgeRight a)
private abbrev model := twoSideMap edgeCrossLeft edgeCrossRight

private theorem quotient_geometric {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    IsQuotientMap (geometric a) := isQuotientMap_twoSideMap _ _ (isClosedEmbedding_edgeLeft a)
      (isClosedEmbedding_edgeRight a) (edgeSide_cover a)

private theorem quotient_model : IsQuotientMap model :=
  isQuotientMap_twoSideMap _ _ isClosedEmbedding_edgeCrossLeft isClosedEmbedding_edgeCrossRight
    edgeCross_cover

private theorem same_fibers {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (s t : EdgeSide ⊕ EdgeSide) : geometric a s = geometric a t ↔ model s = model t := by
  rcases s with z | z <;> rcases t with w | w
  · exact (isClosedEmbedding_edgeLeft a).injective.eq_iff.trans
      isClosedEmbedding_edgeCrossLeft.injective.eq_iff.symm
  · exact edgeLeft_eq_edgeRight_iff a z w
  · exact eq_comm.trans ((edgeLeft_eq_edgeRight_iff a w z).trans eq_comm)
  · exact (isClosedEmbedding_edgeRight a).injective.eq_iff.trans
      isClosedEmbedding_edgeCrossRight.injective.eq_iff.symm

private def toModel {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :=
  (quotient_geometric a).lift model (fun _ _ h => (same_fibers a _ _).mp h)

private def fromModel {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :=
  quotient_model.lift (geometric a) (fun _ _ h => (same_fibers a _ _).mpr h)

private theorem toModel_apply {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z : EdgeSide ⊕ EdgeSide) : toModel a (geometric a z) = model z :=
  DFunLike.congr_fun ((quotient_geometric a).lift_comp model
    (fun _ _ h => (same_fibers a _ _).mp h)) z

private theorem fromModel_apply {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z : EdgeSide ⊕ EdgeSide) : fromModel a (model z) = geometric a z :=
  DFunLike.congr_fun (quotient_model.lift_comp (geometric a)
    (fun _ _ h => (same_fibers a _ _).mpr h)) z

/-- Each full open edge overlap in the actual compact plumbed space has precisely the
two-complex-coordinate cross model. Coordinates continue across the glued closed bidisk. -/
def edgeCoordinates {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    Overlap i j ≃ₜ EdgeCross where
  toFun := toModel a
  invFun := fromModel a
  left_inv x := by
    obtain ⟨z, rfl⟩ := (quotient_geometric a).surjective x
    rw [toModel_apply, fromModel_apply]
  right_inv x := by
    obtain ⟨z, rfl⟩ := quotient_model.surjective x
    rw [fromModel_apply, toModel_apply]
  continuous_toFun := (toModel a).continuous
  continuous_invFun := (fromModel a).continuous

theorem edgeCoordinates_left {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z : EdgeSide) : edgeCoordinates a (edgeLeft a z) = edgeCrossLeft z :=
  toModel_apply a (Sum.inl z)

theorem edgeCoordinates_right {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z : EdgeSide) : edgeCoordinates a (edgeRight a z) = edgeCrossRight z :=
  toModel_apply a (Sum.inr z)

end Smoothability.EightPlumbing
