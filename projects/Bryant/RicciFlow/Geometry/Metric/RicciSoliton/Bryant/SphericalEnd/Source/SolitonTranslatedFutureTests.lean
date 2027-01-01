/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTimeDiagonal

/-! # Finite spatial tests at retained times determine the exact reference metric -/
noncomputable section
open Set Filter MeasureTheory ProbabilityMeasure TopologicalSpace Metric
open scoped Topology ENNReal
universe u v
namespace BryantBlueprint.SteadyTranslation

/-- Physical distance and mass tests on every fixed model ball pass through the
two independent limits. Distances are tested uniformly on compact-range pairs.
The lower mass may depend on the spatial radius and on the radius of the event. -/
theorem isometric_marking_of_future_tests {P : Type v} [MetricSpace P] [SeparableSpace P] (o : P)
    (X : ℕ → ℕ → Type u) [∀ k n, MetricSpace (X k n)]
    [∀ k n, MeasurableSpace (X k n)] [∀ k n, BorelSpace (X k n)]
    (Y : ℕ → Type u) [∀ k, MetricSpace (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, BorelSpace (Y k)]
    {Z : Type u} [MetricSpace Z] [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ k n, ProbabilityMeasure (X k n)) (ν : ∀ k, ProbabilityMeasure (Y k))
    (ν₀ : ProbabilityMeasure Z)
    (hinner : ∀ k, Tendsto (fun n => gromovWassersteinOne (μ k n) (ν k)) atTop (𝓝 0))
    (hfuture : Tendsto (fun k => gromovWassersteinOne (ν k) ν₀) atTop (𝓝 0))
    (z : ∀ k n, P → X k n)
    (hD : ∀ R ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall o R, ∀ y ∈ closedBall o R,
        |dist (z k n x) (z k n y) - dist x y| ≤ ε)
    (hM : ∀ R r : ℝ, 0 < r → ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∀ x ∈ closedBall o R, m ≤ (μ k n).toMeasure (ball (z k n x) r)) :
    ∃ j : P → Z, Isometry j := by
  let δ (m : ℕ) := 1 / ((m : ℝ)+1)
  have hδ (m : ℕ) : 0 < δ m := Nat.one_div_pos_of_nat
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hb hball using fun m : ℕ => hM (m : ℝ) (δ m) (hδ m)
  let A (m k n : ℕ) := ∀ x ∈ closedBall o (m : ℝ), ∀ y ∈ closedBall o (m : ℝ),
    |dist (z k n x) (z k n y) - dist x y| ≤ δ m
  let B (m k n : ℕ) := ∀ x ∈ closedBall o (m : ℝ), b m ≤ (μ k n).toMeasure (ball (z k n x) (δ m))
  let obs (m k n : ℕ) := A m k n ∧ ∀ i ∈ Finset.Iic m, B i k n
  have hobs (m : ℕ) : ∀ᶠ k in atTop, ∀ᶠ n in atTop, obs m k n := by
    have hb' : ∀ᶠ k in atTop, ∀ i ∈ Finset.Iic m, ∀ᶠ n in atTop, B i k n :=
      (eventually_all_finset _).mpr fun i _ => hball i
    filter_upwards [hD m (δ m) (hδ m),hb'] with k hk hk'
    exact hk.and ((eventually_all_finset _).mpr hk')
  obtain ⟨σ,_,n,hobs',e,hcost⟩ := exists_future_cost_diagonal X Y μ ν ν₀ hinner hfuture obs hobs
  let X' (k : ℕ) := X (σ k) (n k)
  apply isometric_marking_of_vanishing_cost X' ν₀ (fun k => μ (σ k) (n k)) e hcost
    (fun k => z (σ k) (n k))
  · intro x r hr _
    have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨m,hxm,hmr⟩ := ((hcast.eventually_ge_atTop (dist x o)).and
      (hlim.eventually_lt_const hr)).exists
    refine ⟨b m,hb m,?_⟩
    filter_upwards [eventually_ge_atTop m] with k hk
    have h := (hobs' k).2.2 m (Finset.mem_Iic.mpr hk) x (mem_closedBall.mpr hxm)
    exact h.trans (measure_mono (ball_subset_ball hmr.le))
  · intro x y
    have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    apply eventually_atTop.mp
    filter_upwards [hlim.eventually_lt_const hε,hcast.eventually_ge_atTop (dist x o),
      hcast.eventually_ge_atTop (dist y o)] with k hk hx hy
    exact ((hobs' k).2.1 x (mem_closedBall.mpr hx) y (mem_closedBall.mpr hy)).trans_lt hk

end BryantBlueprint.SteadyTranslation
