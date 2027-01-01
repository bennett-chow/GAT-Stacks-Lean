/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedIsometry
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedInverse
import Mathlib.Tactic

/-! Actual common-source approximation maps identify coordinates under a limiting isometry. -/
noncomputable section
open scoped NNReal
open Set Metric Filter
open scoped Topology
namespace Metric

/-- Two actual expanding approximation families of the same source spaces,
with compatible coordinate errors tending to zero, determine a pointed
isometry preserving the limit coordinates. -/
theorem exists_coordinate_isometry_of_common_source_approximations
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] (o : ∀ n, X n)
    {Y Z C : Type*} [MetricSpace Y] [MetricSpace Z] [MetricSpace C]
    [ProperSpace Y] [ProperSpace Z] (p : Y) (q : Z)
    (R η α β : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (hη : ∀ n, 0 < η n) (hηR : ∀ n, 4 * η n < R n)
    (hηzero : Tendsto η atTop (𝓝 0)) (hα : Tendsto α atTop (𝓝 0))
    (hβ : Tendsto β atTop (𝓝 0))
    (f : ∀ n, ball (o n) (2 * (2 * R n)) → Y)
    (g : ∀ n, ball (o n) (2 * R n) → Z)
    (hf0 : ∀ n, f n ⟨o n, mem_ball_self (by have := hR n; positivity)⟩ = p)
    (hg0 : ∀ n, g n ⟨o n, mem_ball_self (by have := hR n; positivity)⟩ = q)
    (hfd : ∀ n x y, |dist (f n x) (f n y) - dist x y| ≤ η n)
    (hgd : ∀ n x y, |dist (g n x) (g n y) - dist x y| ≤ 4 * η n)
    (hfden : ∀ n y, y ∈ ball p (2 * (2 * R n) - η n) → ∃ x, dist (f n x) y ≤ η n)
    (hgden : ∀ n z, z ∈ ball q (2 * R n - 4 * η n) → ∃ x, dist (g n x) z ≤ 4 * η n)
    (u : ∀ n, X n → C) (v : Y → C) (w : Z → C) (K : ℝ≥0)
    (hv : LipschitzWith K v) (hw : Continuous w)
    (hcoordf : ∀ n (x : ball (o n) (2 * (2 * R n))),
      dist (u n x) (v (f n x)) ≤ α n)
    (hcoordg : ∀ n (x : ball (o n) (2 * R n)),
      dist (u n x) (w (g n x)) ≤ β n) :
    ∃ F : Y ≃ᵢ Z, F p = q ∧ ∀ y, w (F y) = v y := by
  have hex (n : ℕ) : ∃ F : ball p (R n) → Z,
      F ⟨p, mem_ball_self (hR n)⟩ = q ∧
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ 16 * η n) ∧
      (∀ z, z ∈ ball q (R n - 16 * η n) → ∃ x, dist (F x) z ≤ 16 * η n) ∧
      ∀ y : ball p (R n), dist (v y) (w (F y)) ≤ (α n + (K : ℝ) * η n) + β n := by
    obtain ⟨G, hG0, hGd, hGden, hGc⟩ := exists_pointed_approximation_inverse_preserving
      (o n) p (2 * R n) (η n) (by have := hR n; positivity) (hη n)
      (by have := hηR n; have := hη n; linarith)
      (f n) (hf0 n) (hfd n) (hfden n) (u n) v K hv (α n) (hcoordf n)
    have hGc' (y : ball p (2 * R n)) :
        dist (v y) (u n (G y)) ≤ α n + (K : ℝ) * η n := by
      rw [dist_comm]
      exact hGc y
    simpa only [show 4 * (4 * η n) = 16 * η n by ring] using
      exists_pointed_approximation_comp_preserving p (o n) q (R n) (4 * η n)
        (hR n) (by have := hη n; positivity) (hηR n) G (g n) hG0 (hg0 n) hGd (hgd n)
        hGden (hgden n) v (u n) w (α n + (K : ℝ) * η n) (β n) hGc' (hcoordg n)
  choose F hF0 hFd hFden hFc using hex
  apply exists_pointed_isometry_preserving_of_expanding_approximations p q R
    (fun n => 16 * η n) hR hRtop
    (by simpa using tendsto_const_nhds.mul hηzero) F hF0 hFd hFden v w hw
    (fun n => (α n + (K : ℝ) * η n) + β n)
    (by simpa using (hα.add (tendsto_const_nhds.mul hηzero)).add hβ)
  intro n y
  rw [dist_comm]
  exact hFc n y
end Metric
