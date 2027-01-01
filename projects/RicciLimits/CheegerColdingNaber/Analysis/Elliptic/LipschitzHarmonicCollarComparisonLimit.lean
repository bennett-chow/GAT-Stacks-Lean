/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LipschitzHarmonicCollarTolerance

/-! Actual one-sided harmonic-energy comparison on varying Ricci-bounded manifolds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- For varying complete manifolds, closeness only on a fixed outer collar
and eventual bounds on
the harmonic gradients and competitor energies force the positive normalized
energy difference to zero. The boundary correction is constructed, and no
noncollapsing or energy convergence of the spaces is assumed. -/
theorem tendsto_lipschitz_harmonic_collar_energy_positive_difference
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {a : ℝ} (ha : 0 < a)
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    (f h : ∀ i, M i → ℝ)
    (Kf : ℕ → ℝ≥0)
    (hf : ∀ i x y, edist (f i x) (f i y) ≤ (Kf i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) 1))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 1 →
      laplacian (LeviCivita (g i)) (g i) (h i) x = 0)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hhL : ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (g i) (o i) 1,
      normGradSqFun (g i) (h i) x ≤ L)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 1 \
      riemannianBallOf (g i) (o i) (1 - a) → |f i x - h i x| ≤ δ i) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let energy (u : ∀ i, M i → ℝ) (i : ℕ) :=
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
    (∀ᶠ i in atTop, energy f i ≤ B) →
    Tendsto (fun i => max 0 (energy h i - energy f i)) atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro energy hEB
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, hgood⟩ := exists_pos_lipschitz_harmonic_collar_comparison_tolerance
    (I := I) hn ha hL hB (show 0 < ε / 2 by positivity)
  filter_upwards [hδzero.eventually (gt_mem_nhds ha), hRic, hhL, hEB] with i hi hRicI hLI hBI
  have henergy := hgood (M i) (g i) (hg i) (o i) hRicI (f i) (h i)
    (Kf i) (hf i) (hh i) (hharm i) hBI hLI
    (fun x hx => (hclose i x hx).trans hi.le)
  change energy h i ≤ energy f i + ε / 2 at henergy
  have hmax : max 0 (energy h i - energy f i) ≤ ε / 2 :=
    max_le (by positivity) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
  exact hmax.trans_lt (half_lt_self hε)
end DifferentialGeometry
