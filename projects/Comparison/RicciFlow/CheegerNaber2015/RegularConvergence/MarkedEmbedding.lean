/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.EuclideanComparison

/-! Marked smooth embeddings of a compact Euclidean region into the original manifolds. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {J : Type*} [Finite J]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, ConnectedSpace (M i)]
  [∀ i, SigmaCompactSpace (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
local notation "E" => Coordinates n

theorem RegularChartFamily.eventually_marked_embedding {C : RegularChartFamily J E M g}
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hm : C.HasEuclideanMetric)
    {S : Set E} (hS : IsCompact S) (h0 : 0 ∈ S)
    (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) (j₀ : J) (hj : C.model j₀ 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph (𝓡 n) (𝓡 n) E (M i) ∞,
      S ⊆ e.source ∧ C.center j₀ i ∈ e.target ∧ ‖e.symm (C.center j₀ i)‖ < ε ∧
      (∀ z ∈ e.source, ∀ u v : E, |Geometry.pullbackMetricCoefficients (g i) e z u v -
        ⟪u, v⟫_ℝ| ≤ ε * ‖u‖ * ‖v‖) ∧ ∀ y ∈ S, ∃ j z,
        z ∈ closedBall 0 (C.inner j) ∧ e y = C.chart j i z ∧ dist (C.model j z) y < ε := by
  obtain ⟨O, ho, hSO, hcomp⟩ := C.exists_vector_comparison_near_compact hg hS hcov E
  obtain ⟨p, H, hH, hEq, h⟩ := hcomp id contMDiff_id
  have hP : C.IsLocalComparison p O := h.retract (r := id) ho isOpen_univ
    (fun _ _ => mem_univ _) hH contMDiffOn_id hEq
  obtain ⟨L, hL, hSL, hLO⟩ := exists_compact_between hS ho hSO
  have hz : (0 : E) ∈ C.openWindow L j₀ :=
    ⟨mem_ball_self (C.inner_pos _), by simpa [hj] using hSL h0⟩
  have hmid := C.compactWindow_subset j₀ (C.openWindow_subset j₀ hz)
  have hval := Metric.tendstoUniformlyOn_iff.mp (h.values j₀) ε hε
  filter_upwards [hP.eventually_inverse_on_window ho hL hSL hLO hS hcov hε,
    h.eventually_euclidean_strain hm ho hEq hL hLO
      (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (div_pos hε (by norm_num : (0 : ℝ) < 16))),
    hval] with i hi hstrain hnear
  obtain ⟨e, htarget, hinv, hsource, hsm, htrack⟩ := hi
  obtain ⟨hforward, hmetric⟩ := C.inverse_smooth_and_metric (h.smooth i) hinv htarget hε.le hstrain
  let φ : PartialDiffeomorph (𝓡 n) (𝓡 n) E (M i) ∞ :=
    { e with contMDiffOn_toFun := hforward, contMDiffOn_invFun := hsm }
  have hc := (C.harmonic j₀ i).chart.center
  refine ⟨φ, hsource, ?_, ?_, hmetric, htrack⟩
  · change C.center j₀ i ∈ e.target
    rw [htarget]
    exact mem_iUnion.mpr ⟨j₀, 0, hz, hc⟩
  · change ‖e.symm (C.center j₀ i)‖ < ε
    have hv := hnear 0 (ball_subset_closedBall hmid)
    change dist (H (C.model j₀ 0)) (p i (C.chart j₀ i 0)) < ε at hv
    rw [hj, hEq (hSO h0), hc, id_eq, dist_zero_left] at hv
    simpa [hinv] using hv

/-- Along a single subsequence the marked parameters tend to zero and the metric
coefficients on the whole embedding domain tend to their Euclidean values. -/
theorem RegularChartFamily.exists_marked_embedding_subsequence {C : RegularChartFamily J E M g}
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hm : C.HasEuclideanMetric)
    {S : Set E} (hS : IsCompact S) (h0 : 0 ∈ S)
    (hcov : S ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) (j₀ : J) (hj : C.model j₀ 0 = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) E (M (σ i)) ∞,
      (∀ i, S ⊆ (e i).source) ∧ (∀ i, C.center j₀ (σ i) ∈ (e i).target) ∧
      Tendsto (fun i => (e i).symm (C.center j₀ (σ i))) atTop (𝓝 0) ∧
      (∀ i, ∀ z ∈ (e i).source, ∀ u v : E, |Geometry.pullbackMetricCoefficients
        (g (σ i)) (e i) z u v - ⟪u, v⟫_ℝ| ≤ (1 / ((i : ℝ) + 1)) * ‖u‖ * ‖v‖) ∧
      ∀ i, ∀ y ∈ S, ∃ j z, z ∈ closedBall 0 (C.inner j) ∧ e i y = C.chart j (σ i) z ∧
        dist (C.model j z) y < 1 / ((i : ℝ) + 1) := by
  let δ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hδ (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  obtain ⟨σ, hσ, hall⟩ := extraction_forall_of_eventually' (fun i => eventually_atTop.mp
    (C.eventually_marked_embedding hg hm hS h0 hcov j₀ hj (hδ i)))
  choose e he ht hnear hmetric htrack using hall
  refine ⟨σ, hσ, e, he, ht, ?_, hmetric, htrack⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hnear i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end DifferentialGeometry.HarmonicRadius
