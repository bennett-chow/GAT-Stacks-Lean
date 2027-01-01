/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.ApproximateGeodesic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proper pointed limits of geodesic sources admit constant-speed metric paths.
Source: BBI Theorem8.1.9 and proof via Theorem7.5.1, pp265--266,274.
Here the proper/geodesic specialization is proved directly by approximate segments. -/

noncomputable section
namespace Metric
open Set Filter
open scoped Topology

/-- Proper pointed limits of spaces with constant-speed geodesics have such geodesics. -/
theorem TendstoPointedGromovHausdorff.exists_geodesic
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {p : Y}
    (h : TendstoPointedGromovHausdorff X o p)
    (hseg : ∀ n, ∀ x y : X n, ∃ γ : Path x y,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist x y) (a b : Y) :
    ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b := by
  let R := 4 * (dist a p + dist b p + 5)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε1 : ∀ n, ε n ≤ 1 := by
    intro n
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hεzero : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (k : ℕ) : ∃ F : unitInterval → Y,
      dist (F 0) a ≤ ε k ∧ dist (F 1) b ≤ ε k ∧
      (∀ t, F t ∈ closedBall p (R + 1)) ∧
      ∀ s t, |dist (F s) (F t) - dist s t * dist a b| ≤ 4 * ε k := by
    obtain ⟨n, f, hf0, hfd, hden⟩ := (h R hR (ε k) (hε k)).exists
    exact exists_approximate_segment_of_pointed_approximation (o n) p a b
      (ε k) (hε k) (hε1 k) (hseg n) f hf0 hfd hden
  choose F h0 h1 hbound hdist using hex
  apply exists_geodesic_of_approximate_segments a b p (R + 1) F hbound
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) h0 hεzero
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) h1 hεzero
  · intro s t
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hdist n s t)
      (by simpa using tendsto_const_nhds.mul hεzero)
end Metric
