/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.FiniteNullSphereCover
import CheegerColdingNaber.MeasureTheory.FiniteBallShrinking
import CheegerColdingNaber.Topology.MetricSpace.ShrunkBallSeparation

/-! Actual finite separated continuity regions with admissible outer buffers. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- Uniform local doubling constructs finite separated continuity regions,
with admissible outer buffers and arbitrarily small uncovered mass. This is a
qualitative covering result: it does not assert a uniform radius ratio. -/
theorem exists_finite_buffered_continuity_cover
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (P : X → ℝ → Prop)
    (hP : ∀ x ∈ S, ∀ᶠ R in 𝓝[>] (0 : ℝ), P x R)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Set (X × ℝ), v.Finite ∧ ∃ (r : v → ℝ) (d : ℝ≥0),
      0 < d ∧
      (∀ j : v, j.val.1 ∈ S ∧ 0 < r j ∧ r j < j.val.2 ∧ P j.val.1 j.val.2) ∧
      (∀ j : v, μ (frontier (ball j.val.1 (r j))) = 0) ∧
      (∀ j k : v, j ≠ k → ∀ x ∈ closedBall j.val.1 (r j),
        ∀ y ∈ closedBall k.val.1 (r k), (d : ℝ) ≤ dist x y) ∧
      μ (S \ ⋃ j : v, ball j.val.1 (r j)) < ε := by
  classical
  obtain ⟨v, hv, hp, hdis, hcover⟩ :=
    exists_finite_disjoint_nullSphere_cover μ hS hfin P hP hε
  let : Fintype v := hv.fintype
  have hcover' : μ (S \ ⋃ j : v, closedBall j.val.1 j.val.2) < ε := by
    simpa only [iUnion_subtype] using hcover
  obtain ⟨r, hr, hmass⟩ := exists_shrunk_finite_continuity_balls μ hS hfin
    (fun j : v => j.val.1) (fun j : v => j.val.2)
    (fun j => (hp j.val j.property).2.1)
    (fun j => (hp j.val j.property).2.2.2) hcover'
  have hdis' : Pairwise (fun j k : v => Disjoint (closedBall j.val.1 j.val.2)
      (closedBall k.val.1 k.val.2)) := by
    intro j k hjk
    exact hdis j.property k.property (fun h => hjk (Subtype.ext h))
  obtain ⟨d, hd, hsep⟩ := exists_uniform_separation_shrunk_closedBalls
    (fun j : v => j.val.1) r (fun j : v => j.val.2) (fun j => (hr j).2.1) hdis'
  exact ⟨v, hv, r, d, hd,
    fun j => ⟨(hp j.val j.property).1, (hr j).1, (hr j).2.1,
      (hp j.val j.property).2.2.1⟩,
    fun j => measure_mono_null frontier_ball_subset_sphere (hr j).2.2, hsep, hmass⟩
end MeasureTheory
