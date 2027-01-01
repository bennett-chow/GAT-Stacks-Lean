/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.ChartSlope
import RicciFlow.Topology.MetricSpace.TentRestart

/-! # Outgoing marked convergence directly from positive tested blocks -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- The outgoing comparison from chartwise positive blocks for the actual
tent averages. Only measurable weak limits are needed. Both continuity and
the sharp Lipschitz bound are proved before invoking the metric argument. -/
theorem marked_and_gh_of_positive_tents {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (paths : ∀ᶠ t in p, HasShortCurves (a t))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ) (w : T → X → ℝ)
        (e : T → ℝ) (d : T → ℕ → ℝ) (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        Tendsto e p (𝓝 0) ∧
        ∀ᶠ t in p, HasChartBlockBounds μ m (a t)
          (fun i z => Real.tentSlope (u t i z) (d t i)) (w t) (1 + η) ∧
          Integrable (w t) μ ∧
          Tendsto (d t) atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < d t i) ∧
          (∀ᶠ i in atTop, ∀ z, ConvexOn ℝ (Icc (-R) R) (u t i z) ∧
            ContinuousOn (u t i z) (Icc (-R) R) ∧
            ∀ r ∈ Icc (-R) R, |u t i z r - ψ z r| ≤ e t) ∧
          (∀ᶠ i in atTop, Integrable (fun z => Real.tentSlope (u t i z) (d t i)) μ) ∧
          ∀ s, MeasurableSet s →
            Tendsto (fun i => ∫ z in s, Real.tentSlope (u t i z) (d t i) ∂μ) atTop
              (𝓝 (∫ z in s, w t z ∂μ))) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_weak_tents μ π onto a b cover upper ?_
  intro x y η hη
  obtain ⟨R, H, ψ, w, e, d, u, hR, hH, iH, detects, terminal, he, data⟩ := tests x y η hη
  let P (t : T) (f : X → ℝ) := Continuous f ∧ (w t =ᵐ[μ] f) ∧
    ∀ z z', dist (f z) (f z') ≤ √(1 + η) * dist (a t z) (a t z')
  let F (t : T) := Classical.epsilon (P t)
  have good : ∀ᶠ t in p, P t (F t) := by
    filter_upwards [paths, data] with t path ht
    exact Classical.epsilon_spec (ht.1.exists_sharp_version (by positivity) path)
  refine ⟨R, H, ψ, F, e, d, u, hR, hH, iH, detects, terminal, he, ?_, ?_⟩
  · filter_upwards [good] with t ht
    have bound := ht.2.2 x y
    rw [Real.dist_eq] at bound
    exact (le_abs_self _).trans bound
  · filter_upwards [good, data] with t goodt ht
    obtain ⟨cont, eq, _⟩ := goodt
    obtain ⟨_, iw, hd, pos, nodes, iv, weak⟩ := ht
    refine ⟨cont, iw.congr eq, hd, pos, nodes, iv, ?_⟩
    intro s hs
    have same : (∫ z in s, w t z ∂μ) = ∫ z in s, F t z ∂μ :=
      integral_congr_ae (ae_restrict_of_ae eq)
    rw [← same]
    exact weak s hs

end Metric
