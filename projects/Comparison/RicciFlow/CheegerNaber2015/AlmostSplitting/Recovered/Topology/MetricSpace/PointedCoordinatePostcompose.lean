/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedCoordinateConvergence

/-! Lipschitz maps of coordinates preserve the actual pointed approximations. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace Metric

/-- Postcomposing all source and limit coordinates by one Lipschitz map
preserves pointed coordinate convergence with the same metric maps. -/
theorem TendstoPointedGromovHausdorffWithCoordinates.postcomp
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y C D : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace C] [PseudoMetricSpace D]
    {p : Y} {u : ∀ n, X n → C} {v : Y → C}
    (h : TendstoPointedGromovHausdorffWithCoordinates X o p u v)
    (f : C → D) {K : ℝ≥0} (hf : LipschitzWith K f) :
    TendstoPointedGromovHausdorffWithCoordinates X o p
      (fun n x => f (u n x)) (fun y => f (v y)) := by
  intro R hR ε hε
  let δ : ℝ := ε / ((K : ℝ) + 1)
  have hden : 0 < (K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : δ * ((K : ℝ) + 1) = ε := by dsimp [δ]; field_simp
  have hδle : δ ≤ ε := by nlinarith [K.coe_nonneg]
  filter_upwards [h R hR δ hδ] with n hn
  obtain ⟨F, hF, hd, hden, hc⟩ := hn
  refine ⟨F, hF, fun x y => (hd x y).trans hδle, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hden y (ball_subset_ball (by linarith) hy)
    exact ⟨x, hx.trans hδle⟩
  · intro x
    have hh := (hf.dist_le_mul (u n x) (v (F x))).trans
      (mul_le_mul_of_nonneg_left (hc x) K.coe_nonneg)
    exact hh.trans (by nlinarith)
end Metric
