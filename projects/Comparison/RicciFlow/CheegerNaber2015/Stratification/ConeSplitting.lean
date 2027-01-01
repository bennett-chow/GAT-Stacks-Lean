/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.LocalSplitting
import RicciFlow.CheegerNaber2015.Stratification.Symmetry

/-! Exact cone splitting for the symmetry tests of Cheeger–Naber, Section 7. -/

noncomputable section

open GromovHausdorff
open scoped NNReal

universe u

namespace Metric

/-- Restricting a based isometry gives zero GH distance between the original closed balls. -/
theorem ghDistClosedBalls_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] (e : X ≃ᵢ Y) (x : X) (r : ℝ≥0) :
    ghDistClosedBalls x (e x) r = 0 := by
  let : Nonempty (closedBall x r) := ⟨⟨x, mem_closedBall_self r.property⟩⟩
  let : Nonempty (closedBall (e x) r) := ⟨⟨e x, mem_closedBall_self r.property⟩⟩
  let : CompactSpace (closedBall x r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (closedBall (e x) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  change dist (toGHSpace (closedBall x r)) (toGHSpace (closedBall (e x) r)) = 0
  rw [dist_eq_zero, toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  exact ⟨{ toFun := fun z => ⟨e z, by rw [mem_closedBall, e.dist_eq]; exact z.property⟩
           invFun := fun z => ⟨e.symm z, by
             rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]; exact z.property⟩
           left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
           right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
           isometry_toFun := Isometry.of_dist_eq (fun _ _ => e.dist_eq _ _) }⟩

namespace SplitCone

variable {k : ℕ} {Z : Type u} {W : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace W]

/-- A second, overlapping cone chart off the axis increases the symmetry rank of the whole space. -/
theorem isKSymmetric_succ_of_coneBall (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    {R : ℝ} (hR : dist vertex x < R)
    (e : closedBall x R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone W) R)
    (he : (e ⟨x, mem_closedBall_self (dist_nonneg.trans hR.le)⟩).val = EuclideanCone.vertex) :
    IsKSymmetric (k + 1) (SplitCone k Z) :=
  ⟨EuclideanCone.equator x.snd, inferInstance, inferInstance,
    ⟨(splitOfOverlappingConeBall x hx hR e he).symm⟩⟩

/-- At the old vertex, every positive observation scale passes the higher-rank ball test. -/
theorem quantitativelySymmetric_succ_of_coneBall (x : SplitCone k Z)
    (hx : EuclideanCone.vertex ≠ x.snd) {R : ℝ} (hR : dist vertex x < R)
    (e : closedBall x R ≃ᵢ closedBall (EuclideanCone.vertex : EuclideanCone W) R)
    (he : (e ⟨x, mem_closedBall_self (dist_nonneg.trans hR.le)⟩).val = EuclideanCone.vertex)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ≥0} (hs : 0 < s) :
    IsQuantitativelySymmetric (k + 1) ε s (vertex : SplitCone k Z) := by
  let f := splitOfOverlappingConeBall x hx hR e he
  have hv : f.symm vertex = vertex := f.injective (by rw [f.apply_symm_apply]; exact
    (splitOfOverlappingConeBall_vertex x hx hR e he).symm)
  refine ⟨EuclideanCone.equator x.snd, inferInstance, inferInstance, ?_⟩
  rw [← hv, ghDistClosedBalls_isometry]
  exact mul_pos hε hs

end SplitCone
end Metric
