/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.Assemble

/-! Extraction of a finite aligned harmonic-coordinate family from a single Euclidean GH test. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
universe u
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)

/-- Vanishing Ricci norm and unmarked GH convergence of the radius-two balls give
simultaneous genuine harmonic charts covering the closed Euclidean radius-4/3 ball.
One distinguished chart is centered at the original marked center for every index. -/
theorem exists_euclideanTwoBallCover {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
    Tendsto (fun i => ghDistClosedBalls (p i) (0 : Euc n) 2) atTop (𝓝 0) →
    ∃ (σ : ℕ → ℕ) (J : Finset (Euc n))
      (W : TwoBallComparisons (fun i => g (σ i)) (fun i => p (σ i)))
      (C : RegularChartFamily J (Euc n) (fun i => M (σ i)) (fun i => g (σ i))),
      StrictMono σ ∧ IsEuclideanTwoBallCover W C := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro H
  obtain ⟨W⟩ := nonempty_twoBallComparisons g hg p H
  obtain ⟨δ, hδ, r, hr, hr₁, hchart⟩ :=
    exists_uniform_interior_chart_radius_of_euclidean_ball.{u} hn 1
  obtain ⟨τ, hτ, hall⟩ := extraction_forall_of_eventually (fun _ : ℕ =>
    hRic.and ((hη.eventually_lt_const zero_lt_one).and
      ((H.eventually_lt_const hδ).and
        (W.error_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 30)))))
  let W' := W.reindex τ hτ
  obtain ⟨J, h0, hJ, hnet⟩ := exists_twoBall_net (n := n) hr
  obtain ⟨c, hc, he, hb⟩ := W'.exists_marked_centers (fun i => (hall i).2.2.2) hJ
  have Hc (j : J) (i : ℕ) := hchart (M (τ i)) (g (τ i)) (hg (τ i)) (p (τ i))
    (fun z => ((hall i).1 z).trans (hall i).2.1.le) (hall i).2.2.1 (c j i) (hc j i)
  choose φ hφ using Hc
  obtain ⟨σ, hσ, C, Hcov⟩ := exists_euclideanTwoBallCover_of_marked_charts
    (fun i => g (τ i)) (fun i => p (τ i)) W' hr hr₁ h0 hnet c φ hφ hc he hb
    (hη.comp hτ.tendsto_atTop) (fun i => (hall i).1)
  exact ⟨τ ∘ σ, J, W'.reindex σ hσ, C, hτ.comp hσ, Hcov⟩

end DifferentialGeometry.HarmonicRadius
