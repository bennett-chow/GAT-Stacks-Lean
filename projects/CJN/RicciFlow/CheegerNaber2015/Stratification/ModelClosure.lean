/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.ClosedModels
import RicciFlow.CheegerNaber2015.Stratification.ConeSplitting

/-! Compact-ball GH comparison and closedness of the pointed symmetry models in Section 7. -/

noncomputable section

open GromovHausdorff
open scoped NNReal

universe u

namespace Metric

/-- The compact GH point of a closed ambient-distance ball. -/
def closedBallGHPoint {X : Type*} [MetricSpace X] [ProperSpace X] (x : X) (r : ℝ≥0) : GHSpace :=
  letI : Nonempty (closedBall x r) := ⟨⟨x, mem_closedBall_self r.property⟩⟩
  letI : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  toGHSpace (closedBall x r)

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [ProperSpace X] [ProperSpace Y] [ProperSpace Z]

theorem ghDistClosedBalls_triangle (x : X) (y : Y) (z : Z) (r : ℝ≥0) :
    ghDistClosedBalls x z r ≤ ghDistClosedBalls x y r + ghDistClosedBalls y z r :=
  dist_triangle (closedBallGHPoint x r) (closedBallGHPoint y r) (closedBallGHPoint z r)

theorem ghDistClosedBalls_comm (x : X) (y : Y) (r : ℝ≥0) :
    ghDistClosedBalls x y r = ghDistClosedBalls y x r :=
  dist_comm (closedBallGHPoint x r) (closedBallGHPoint y r)

theorem ghDistClosedBalls_map_right (x : X) (e : Y ≃ᵢ Z) (y : Y) (r : ℝ≥0) :
    ghDistClosedBalls x (e y) r = ghDistClosedBalls x y r := by
  have h : closedBallGHPoint y r = closedBallGHPoint (e y) r :=
    dist_eq_zero.mp (show dist _ _ = 0 from ghDistClosedBalls_isometry e y r)
  change dist _ (closedBallGHPoint (e y) r) = dist _ (closedBallGHPoint y r)
  rw [h]

namespace SplitCone

/-- Transport any small-universe link to the universe of the particular geometric model. -/
def liftLinkIsometry (k : ℕ) (W : Type*) [MetricSpace W] :
    SplitCone k W ≃ᵢ SplitCone k (ULift.{u} W) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _)
    (EuclideanCone.congr ⟨Equiv.ulift.symm, fun _ _ => rfl⟩)

/-- A prescribed proper pointed limit of k-split models is k-symmetric in Definition 2.4.
The witness identifies the specified point of the limit with the new model vertex. -/
theorem exists_pointed_model_of_limit (k : ℕ) (A : ℕ → Type*)
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    {M : Type u} [MetricSpace M] [ProperSpace M] (p : M)
    (h : TendstoPointedGromovHausdorff (fun i => SplitCone k (A i)) (fun _ => vertex) p) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompactSpace W) (e : M ≃ᵢ SplitCone k W),
      e p = vertex := by
  obtain ⟨W, mW, cW, e, he⟩ := exists_pointed_splitCone_of_limit k A p h
  exact ⟨ULift.{u} W, inferInstance, inferInstance, e.trans (liftLinkIsometry k W), by
    change liftLinkIsometry k W (e p) = vertex; rw [he]; rfl⟩

theorem isQuantitativelySymmetric_of_model_limit (k : ℕ) (A : ℕ → Type*)
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    {M : Type u} [MetricSpace M] [ProperSpace M] (p : M)
    (h : TendstoPointedGromovHausdorff (fun i => SplitCone k (A i)) (fun _ => vertex) p)
    {ε : ℝ} (he : 0 < ε) {r : ℝ≥0} (hr : 0 < r) : IsQuantitativelySymmetric k ε r p := by
  obtain ⟨W, mW, cW, e, hv⟩ := exists_pointed_model_of_limit k A p h
  refine ⟨W, mW, cW, ?_⟩
  rw [← hv, ghDistClosedBalls_isometry]
  exact mul_pos he hr

end SplitCone
end Metric
