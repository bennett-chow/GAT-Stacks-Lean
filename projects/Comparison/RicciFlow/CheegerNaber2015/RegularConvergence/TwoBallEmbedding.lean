/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanCover.TwoBall
import RicciFlow.CheegerNaber2015.RegularConvergence.MarkedEmbedding

/-! Extraction of a finite aligned harmonic-coordinate family from a single Euclidean GH test. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle
universe u
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)

/-- A single smooth marked parameter domain contains the closed Euclidean 4/3-ball.
Along a subsequence its pullback metric tends uniformly to the Euclidean metric. -/
theorem exists_euclideanTwoBall_embeddings {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u)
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
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ (W : TwoBallComparisons (fun i => g (σ i)) (fun i => p (σ i)))
        (e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) (M (σ i)) ∞),
        (∀ i, closedBall 0 (4 / 3 : ℝ) ⊆ (e i).source) ∧ (∀ i, p (σ i) ∈ (e i).target) ∧
        Tendsto (fun i => (e i).symm (p (σ i))) atTop (𝓝 0) ∧
        (∀ i, ∀ z ∈ (e i).source, ∀ u v : Euc n, |pullbackMetricCoefficients
          (g (σ i)) (e i) z u v - ⟪u, v⟫_ℝ| ≤ (1 / ((i : ℝ) + 1)) * ‖u‖ * ‖v‖) ∧
        (∀ i, ∀ y ∈ closedBall 0 (4 / 3 : ℝ),
          (riemannianEDistOf (g (σ i)) (e i y) (p (σ i))).toReal < 2) ∧
        TendstoUniformlyOn (fun i y => W.map i (e i y)) id atTop (closedBall 0 (4 / 3 : ℝ)) := by
  classical
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro H
  obtain ⟨σ, J, W, C, hσ, hc⟩ := exists_euclideanTwoBallCover hn M g hg p hη hRic H
  obtain ⟨j, hj, hj₀⟩ := hc.marked
  have hcenter i : C.center j i = p (σ i) := (C.harmonic j i).chart.center.symm.trans (hj i)
  obtain ⟨τ, hτ, e, hsrc, ht, hbase, hmetric, htrack⟩ := C.exists_marked_embedding_subsequence
    (fun i => hg (σ i)) hc.metric (isCompact_closedBall (0 : Euc n) (4 / 3))
    (mem_closedBall_self (by norm_num)) (fun x hx => mem_iUnion.mpr (hc.cover x hx)) j hj₀
  refine ⟨fun i => σ (τ i), hσ.comp hτ, W.reindex τ hτ, e, hsrc, ?_, ?_, hmetric, ?_, ?_⟩
  · simpa only [hcenter] using ht
  · simpa only [hcenter] using hbase
  · intro i y hy
    obtain ⟨j, z, hz, hz', _⟩ := htrack i y hy
    rw [hz']
    exact hc.interior j (τ i) z (closedBall_subset_closedBall (C.inner_lt j).le hz)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hδ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (half_pos hε)
    filter_upwards [hτ.tendsto_atTop.eventually (eventually_all.mpr fun j => hc.agreement j
      (ε / 2) (half_pos hε)), hδ] with i hi hsmall
    intro y hy
    obtain ⟨j, z, hz, hz', ht⟩ := htrack i y hy
    change dist y (W.map (τ i) (e i y)) < ε
    rw [hz']
    have h₁ := hi j z (closedBall_subset_closedBall (C.inner_lt j).le hz)
    linarith [dist_triangle y (C.model j z) (W.map (τ i) (C.chart j (τ i) z)),
      dist_comm y (C.model j z)]

end DifferentialGeometry.HarmonicRadius
