/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateConvergence

/-! # Coordinate-preserving approximations on prescribed observation balls -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

/-- A based finite-scale approximation carrying source labels to target labels.
The map can be evaluated everywhere, and only its values on the observation
ball enter the bounds. -/
structure IsCoordinateApproximationOnBall {X Y C : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace C] (o : X) (p : Y) (u : X → C) (v : Y → C)
    (R δ : ℝ) (F : X → Y) : Prop where
  base : F o = p
  distortion : ∀ x ∈ ball o R, ∀ y ∈ ball o R, |dist (F x) (F y) - dist x y| ≤ δ
  dense : ∀ y ∈ ball p (R - δ), ∃ x ∈ ball o R, dist (F x) y ≤ δ
  labels : ∀ x ∈ ball o R, dist (u x) (v (F x)) ≤ δ

/-- A strict subsequence has based, labeled approximations on any prescribed
observation balls and at any prescribed positive errors. An arbitrary
specified isometry identifies the limiting space with the desired model. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.exists_subseq_approximations
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {o : ∀ i, X i}
    {Y Z C : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] [PseudoMetricSpace C]
    {p : Y} {u : ∀ i, X i → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (e : Y ≃ᵢ Z) (w : Z → C) (hw : ∀ y, w (e y) = v y)
    (R δ : ℕ → ℝ) (hR : ∀ i, 0 < R i) (hδ : ∀ i, 0 < δ i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ∀ i, X (φ i) → Z,
      ∀ i, IsCoordinateApproximationOnBall (o (φ i)) (e p) (u (φ i)) w (R i) (δ i) (F i) := by
  classical
  obtain ⟨φ, hφ, hf⟩ := extraction_forall_of_frequently
    (fun i => (h _ (hR i) _ (hδ i)).frequently)
  choose f hb hd hden hl using hf
  let F (i : ℕ) (x : X (φ i)) := if hx : x ∈ ball (o (φ i)) (R i) then e (f i ⟨x, hx⟩) else e p
  have heq (i : ℕ) (x : X (φ i)) (hx : x ∈ ball (o (φ i)) (R i)) :
      F i x = e (f i ⟨x, hx⟩) := dite_eq_left hx
  refine ⟨φ, hφ, F, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [heq i _ (mem_ball_self (hR i)), hb i]
  · intro x hx y hy
    rw [heq i _ hx, heq i _ hy, e.dist_eq]
    exact hd i ⟨x, hx⟩ ⟨y, hy⟩
  · intro z hz
    have hz' : e.symm z ∈ ball p (R i - δ i) := by
      rwa [mem_ball, ← e.dist_eq, e.apply_symm_apply]
    obtain ⟨x, hx⟩ := hden i _ hz'
    refine ⟨x.val, x.property, ?_⟩
    rw [heq i _ x.property, ← e.apply_symm_apply z, e.dist_eq]
    exact hx
  · intro x hx
    rw [heq i _ hx, hw]
    exact hl i ⟨x, hx⟩

end Metric
