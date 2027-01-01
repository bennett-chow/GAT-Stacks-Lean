/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CentralRestart
import RicciFlow.Analysis.Elliptic.ResolutionGrids

/-! # The outgoing metric theorem with one-step interior estimates -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- Comparison grids are constructed from approximating elliptic
equations. The actual implicit grids, geometric and regularity
hypotheses, profile tests and metric data remain inputs. -/
theorem marked_and_gh_of_resolution_grids {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (S I V₀ : Type*) [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [CompactSpace S] [T2Space S] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [FiniteDimensional ℝ V₀]
    (W : Type*) (n : ℕ)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {K' : Type*} [TopologicalSpace K'] [CompactSpace K'] (q : X → K')
    (Ω : Measure X) [IsFiniteMeasure Ω] [Ω.IsOpenPosMeasure]
    (time : T → ℝ) (ht : Tendsto time p (𝓝 0)) (pos : ∀ᶠ t in p, 0 < time t)
    (flow D : ℝ × X → ℝ)
    (π : ∀ t, Z t → Y) (onto : ∀ t, Function.Surjective (π t))
    (a : ∀ t, X → Z t) (b : X → Y)
    (paths : ∀ᶠ t in p, HasShortCurves (a t))
    (cover : ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (s : Fin n → X),
      ∀ᶠ t in p, ∀ z, ∃ i, dist z (a t (s i)) ≤ r ∧ dist (π t z) (b (s i)) ≤ r)
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in p, dist (a t x) (a t y) ≤ dist (b x) (b y) + r)
    (tests : ∀ x y, ∀ η : ℝ, 0 < η →
      ∃ (R K : ℝ) (H : X → ℝ) (ψ : X → ℝ → ℝ) (F : Y × ℝ → ℝ)
        (u : T → ℕ → X → ℝ → ℝ),
        0 < R ∧ Continuous H ∧ Integrable H μ ∧ dist (b x) (b y) ≤ H x - H y + η ∧
        (∀ z, |H z| ≤ K) ∧ ContinuousOn F (univ ×ˢ Icc (-R) R) ∧
        (∀ z, ∀ r ∈ Icc (-R) R, ψ z r = F (b z, r)) ∧
        (∀ z, ConvexOn ℝ (Icc (-R) R) (ψ z) ∧ ∀ r ∈ Icc (-R) R,
          ψ z r ≤ ψ z 0 + r * H z + (1 + η) * r ^ 2 / 4) ∧
        (∀ s ∈ Icc (-R) R, HasInitialBarriers p time Ω n q (fun z => ψ z s)
          (fun t i z => u t i z s)) ∧
        ∀ᶠ t in p, HasPrescribedCharts μ m (a t) (fun z => flow (time t, z)) (u t) ∧
          (∃ T₀ b₀ N τ V, ∃ j : ℕ → ℕ,
            HasResolutionGrids S I V₀ Ω n q (fun z => ψ z 0) T₀ b₀ flow D N τ V ∧
            (∀ᶠ i in atTop, j i ≤ N i) ∧
            Tendsto (fun i => τ i (j i)) atTop (𝓝 (time t)) ∧
            ∀ᶠ i in atTop, ∀ z, V i (j i) z = u t i z 0) ∧
          (∀ i, IsProfileMesh W n R ψ (u t i)) ∧
          ∀ᶠ i in atTop, Continuous (Function.uncurry (u t i)) ∧ HasVerticalCharts m R (u t i)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_central_grids m W n ν μ q Ω time ht pos flow D π onto a b
    paths cover upper ?_
  intro x y η hη
  obtain ⟨R, K, H, ψ, F, u, hR, hH, iH, detects, bound, cf, pull, terminal, traces, data⟩ :=
    tests x y η hη
  refine ⟨R, K, H, ψ, F, u, hR, hH, iH, detects, bound, cf, pull, terminal, traces, ?_⟩
  filter_upwards [data] with t h
  obtain ⟨charts, ⟨T₀, b₀, N, τ, V, j, grids, inside, lim, same⟩, mesh, vert⟩ := h
  obtain ⟨central, start⟩ := grids.central
  exact ⟨charts, ⟨T₀, b₀, N, τ, V, j, central, start, inside, lim, same⟩, mesh, vert⟩

end Metric
