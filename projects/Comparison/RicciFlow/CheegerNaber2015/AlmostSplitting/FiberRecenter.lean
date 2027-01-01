/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.CoordinateApproximations
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedRecenter

/-! # Recenter ambient convergence at points with a specified source property -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Metric

/-- A target point approximated by source points satisfying P is a pointed
limit based at actual P-points. The ambient convergence uses the same
observation maps up to recentering, and the new source centers stay bounded. -/
theorem exists_recentered_subseq_of_approximable_points
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] (o : ∀ i, X i)
    {Y V : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace V] (p q : Y)
    (P : ∀ i, X i → Prop) {u : ∀ i, X i → V} {v : Y → V} (F : ∀ i, X i → Y)
    {R δ : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hF : ∀ i, IsCoordinateApproximationOnBall (o i) p (u i) v (R i) (δ i) (F i))
    (hq : ∀ η > 0, ∀ᶠ i in atTop, ∃ x ∈ ball (o i) (R i), P i x ∧ dist (F i x) q < η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ∀ j, X (φ j),
      (∀ j, P (φ j) (x j)) ∧ (∀ j, dist (x j) (o (φ j)) ≤ dist q p + 2) ∧
      TendstoPointedGromovHausdorff (fun j => X (φ j)) x q := by
  let r (j : ℕ) := (j : ℝ) + 1
  let η (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hη1 (j : ℕ) : η j ≤ 1 := by
    dsimp [η]
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hselect (j : ℕ) := ((hRtop.eventually_gt_atTop (r j + dist q p + 4 * η j)).and
    (hδ.eventually_lt_const (hη j))).and (hq _ (hη j))
  obtain ⟨φ, hφ, hsel⟩ := extraction_forall_of_eventually hselect
  choose x hx hxP hxq using fun j => (hsel j).2
  have happrox (j : ℕ) := exists_pointed_approximation_recenter (o (φ j)) p q
    (R (φ j)) (r j) (η j) (hR _) (hr j) (hη j) (hsel j).1.1
    (fun x => F (φ j) x.val) (hF (φ j)).base (fun a b =>
      ((hF (φ j)).distortion a.val a.property b.val b.property).trans (hsel j).1.2.le)
    (fun y hy => by
        obtain ⟨z, hz, hzy⟩ := (hF (φ j)).dense y
          (ball_subset_ball (by linarith [(hsel j).1.2] : R (φ j) - η j ≤ R (φ j) - δ (φ j)) hy)
        exact ⟨⟨z,hz⟩, hzy.trans (hsel j).1.2.le⟩) ⟨x j, hx j⟩ (hxq j).le
  choose hbound f hb hd hden using happrox
  refine ⟨φ, hφ, x, hxP, fun j => (hbound j).trans (by linarith [hη1 j]), ?_⟩
  have hrTop : Tendsto r atTop atTop := tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ))
    (fun j => by dsimp [r]; linarith) tendsto_natCast_atTop_atTop
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendstoPointedGromovHausdorff_of_expanding_approximations _ x q r (fun j => 4 * η j)
    hr hrTop (by simpa using hη0.const_mul 4) f hb hd hden

end Metric
