/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.WeakBlock
import RicciFlow.Topology.MetricSpace.PositiveTentRestart

/-! # Outgoing convergence without a supplied weak limit -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- Extract the weak limits of the actual tent slopes, then use positivity
to prove the sharp Lipschitz estimate. The mesh subsequence may depend on
time and on the detecting family. The labels and finite nets stay fixed. -/
theorem marked_and_gh_of_bounded_tents {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (paths : ∀ᶠ t in p, HasShortCurves (a t))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ)
        (e : T → ℝ) (d : T → ℕ → ℝ) (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        Tendsto e p (𝓝 0) ∧
        ∀ᶠ t in p, HasL2BlockTests μ m (a t)
          (fun i z => Real.tentSlope (u t i z) (d t i)) (1 + η) ∧
          Tendsto (d t) atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < d t i) ∧
          (∀ᶠ i in atTop, ∀ z, ConvexOn ℝ (Icc (-R) R) (u t i z) ∧
            ContinuousOn (u t i z) (Icc (-R) R) ∧
            ∀ r ∈ Icc (-R) R, |u t i z r - ψ z r| ≤ e t) ∧
          ∃ K : ℝ, ∀ᶠ i in atTop,
            AEStronglyMeasurable (fun z => Real.tentSlope (u t i z) (d t i)) μ ∧
            ∀ᵐ z ∂μ, ‖Real.tentSlope (u t i z) (d t i)‖ ≤ K) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_positive_tents m μ π onto a b paths cover upper ?_
  intro x y η hη
  obtain ⟨R, H, ψ, e, d, u, hR, hH, iH, detects, terminal, he, data⟩ := tests x y η hη
  let w (t : T) (i : ℕ) (z : X) := Real.tentSlope (u t i z) (d t i)
  let P (t : T) (q : (ℕ → ℕ) × (X → ℝ)) :=
    StrictMono q.1 ∧ HasChartBlockBounds μ m (a t) (w t ∘ q.1) q.2 (1 + η) ∧ Integrable q.2 μ ∧
    (∀ᶠ i in atTop, Integrable (w t (q.1 i)) μ) ∧
    ∀ s, MeasurableSet s →
      Tendsto (fun i => ∫ z in s, w t (q.1 i) z ∂μ) atTop (𝓝 (∫ z in s, q.2 z ∂μ))
  let Q (t : T) := Classical.epsilon (P t)
  refine ⟨R, H, ψ, fun t => (Q t).2, e, fun t => d t ∘ (Q t).1, fun t => u t ∘ (Q t).1,
    hR, hH, iH, detects, terminal, he, ?_⟩
  filter_upwards [data] with t ht
  obtain ⟨blocks, hd, pos, nodes, K, bound⟩ := ht
  obtain ⟨σ, f, hf⟩ := blocks.extract bound
  have h : P t (Q t) := Classical.epsilon_spec (show ∃ q, P t q from ⟨(σ, f), hf⟩)
  obtain ⟨mono, chart, intf, intw, lim⟩ := h
  exact ⟨chart, intf, hd.comp mono.tendsto_atTop, mono.tendsto_atTop.eventually pos,
    mono.tendsto_atTop.eventually nodes, intw, lim⟩

end Metric
