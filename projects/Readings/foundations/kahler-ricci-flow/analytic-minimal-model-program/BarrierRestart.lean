/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.InitialMeshTrace
import RicciFlow.Analysis.Elliptic.MeshRestart

/-! # The outgoing metric theorem using discrete barriers -/

open Set Filter MeasureTheory
open scoped Topology

namespace Metric

/-- Replace the trace convergence hypothesis with the equations,
barriers, local averages and volume bounds for each fixed input.
Identification at fixed positive time is still required. -/
theorem marked_and_gh_of_barrier_meshes {E T X Y : Type*} {p : Filter T} {Z : T → Type*}
    [∀ t, MetricSpace (Z t)] [∀ t, CompactSpace (Z t)] [∀ t, Nonempty (Z t)]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (W : Type*) (n : ℕ)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure]
    (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {K' : Type*} [TopologicalSpace K'] [CompactSpace K'] (q : X → K')
    (Ω : Measure X) [IsFiniteMeasure Ω] [Ω.IsOpenPosMeasure]
    (time : T → ℝ) (ht : Tendsto time p (𝓝 0)) (pos : ∀ᶠ t in p, 0 ≤ time t)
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
        ∀ᶠ t in p, HasJointTentCharts μ m (a t) (u t) ∧
          (∀ i, IsProfileMesh W n R ψ (u t i)) ∧
          ∀ᶠ i in atTop, Continuous (Function.uncurry (u t i)) ∧ HasVerticalCharts m R (u t i)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in p, ∀ z z',
      |dist z z' - dist (π t z) (π t z')| < ε) ∧
    Tendsto (fun t => GromovHausdorff.ghDist (Z t) Y) p (𝓝 0) := by
  refine marked_and_gh_of_elliptic_meshes m W n ν μ π onto a b paths cover upper ?_
  intro x y η hη
  obtain ⟨R, K, H, ψ, F, u, hR, hH, iH, detects, bound, cf, pull, terminal, traces, data⟩ :=
    tests x y η hη
  exact ⟨R, K, H, ψ, F, u, hR, hH, iH, detects, bound, cf, pull, terminal,
    fun s hs _ he => (traces s hs).trace ht pos he, data⟩

end Metric
