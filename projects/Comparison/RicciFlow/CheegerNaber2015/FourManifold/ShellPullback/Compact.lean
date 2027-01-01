/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.FixedTest
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Metric
import RicciFlow.CheegerNaber2015.FourManifold.ShellEmbedding.Capture

/-! Smooth marked embeddings with C¹ metric convergence on each fixed parameter compact. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle

/-- C¹ convergence of the metrics after pulling back by this same sequence of actual smooth
embeddings. Both norms are the uniform operator norms in each fixed Euclidean test. -/
def HasC1PullbackConvergence {n : ℕ} {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] (q : SmoothRiemannianMetric I N)
    {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (e : ∀ i, N → M i) (K : Set N) : Prop :=
  ∀ (θ : Coordinates n → N) (S B : Set (Coordinates n)), IsOpen S →
    ContMDiffOn (𝓡 n) I ∞ θ S → IsCompact B → B ⊆ S → MapsTo θ B K →
    TendstoUniformlyOn (fun i => pullbackMetricCoefficients (g i) (e i ∘ θ))
      (pullbackMetricCoefficients q θ) atTop B ∧
    TendstoUniformlyOn (fun i => fderiv ℝ (pullbackMetricCoefficients (g i) (e i ∘ θ)))
      (fderiv ℝ (pullbackMetricCoefficients q θ)) atTop B

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
  {Y : Type*} [MetricSpace Y] {U : TopologicalSpace.Opens Y}
  [ChartedSpace (Coordinates n) U] [IsManifold (𝓡 n) ∞ U] [SigmaCompactSpace U]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, ConnectedSpace (M i)]
  [∀ i, SigmaCompactSpace (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}
  {J : Type*} [Finite J] {C : RegularChartFamily J U M g} {q : SmoothRiemannianMetric (𝓡 n) U}
  {p : ∀ i, M i} {F : ∀ i, M i → Y} {K : Set U}

/-- The embeddings agree with the prescribed GH marks, have asymptotically zero intrinsic
metric strain, and capture every bounded original point whose mark lies in a fixed buffer
of the chosen compact region. One subsequence and one embedding serve all these estimates. -/
theorem IsRegularChartCover.exists_marked_C1_embeddings
    (H : IsRegularChartCover q C p F ((Subtype.val : U → Y) '' K))
    {R : ℝ} (hRic : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ R)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ (σ : ℕ → ℕ) (e : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) U (M (σ i)) ∞) (d : ℝ),
      StrictMono σ ∧ 0 < d ∧ (∀ i, K ⊆ (e i).source) ∧
      (∀ i, IsMetricApproximation q (g (σ i)) (e i) (1 / ((i:ℝ)+1))) ∧
      HasC1PullbackConvergence q (fun i => g (σ i)) (fun i => e i) K ∧
      TendstoUniformlyOn (fun i z => F (σ i) (e i z)) Subtype.val atTop K ∧
      (∀ i, ∀ z ∈ (e i).target, dist (((e i).symm z : U) : Y) (F (σ i) z) < 2 / ((i:ℝ)+1)) ∧
      (∃ B : ℝ, ∀ i, ∀ z ∈ K, (riemannianEDistOf (g (σ i)) (e i z) (p (σ i))).toReal ≤ B) ∧
      ∀ D : ℝ, ∀ᶠ i in atTop, ∀ z, (riemannianEDistOf (g (σ i)) z (p (σ i))).toReal < D →
        F (σ i) z ∈ cthickening d ((Subtype.val : U → Y) '' K) → z ∈ (e i).target := by
  let hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j) :=
    fun z hz => mem_iUnion.mpr (H.cover (mem_image_of_mem _ hz))
  obtain ⟨O,P,ho,hKO,H₂⟩ := C.exists_secondLocalComparison hg hK hne hcov
  let hP := H₂.toIsLocalComparison
  let : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace (Coordinates n) U
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK ho hKO
  obtain ⟨d,hd,hcap⟩ := H.captures_sourceWindow hK hKL
  let a (k : ℕ) := 1 / ((k:ℝ)+1)
  have ha k : 0 < a k := by dsimp [a]; positivity
  have hb k : 0 < min (1/16 : ℝ) (a k/16) := lt_min (by norm_num) (by positivity)
  choose Bj hBj using H.bounded
  obtain ⟨B,hB⟩ := (finite_range Bj).bddAbove
  have hstep k : ∀ᶠ i in atTop, ∃ e : PartialDiffeomorph (𝓡 n) (𝓡 n) U (M i) ∞,
      e.target = C.sourceWindow L i ∧ (e.symm : M i → U) = P i ∧ K ⊆ e.source ∧
      IsMetricApproximation q (g i) e (a k) ∧
      (∀ z ∈ e.target, dist ((e.symm z : U) : Y) (F i z) < 2*a k) ∧
      (∀ z ∈ K, (riemannianEDistOf (g i) (e z) (p i)).toReal ≤ B) ∧
      ∀ z ∈ K, dist (z : Y) (F i (e z)) < 2 * a k := by
    have hcomp j := (hP.estimates j _ (C.isCompact_compactWindow hL j)
      (C.compactWindow_subset j) fun _ hx => hLO hx.2).2.1
    filter_upwards [hP.eventually_diffeomorph_on_window ho hL hKL hLO hK hcov (ha k),
      hP.eventually_chart_strain q H.metric hL hLO (hb k),
      eventually_all.mpr fun j => H.comparison j (a k) (ha k), eventually_all.mpr hBj,
      eventually_all.mpr fun j => Metric.tendstoUniformlyOn_iff.mp (hcomp j) (a k) (ha k)]
      with i hi hstrain hmarks hbounds hcompare
    obtain ⟨e,ht,hinv,hs,htrack⟩ := hi
    refine ⟨e,ht,hinv,hs,C.isMetricApproximation_of_chart_strain q e ht (ha k) (hinv ▸ hstrain),
      ?_,?_,?_⟩
    · intro z hz
      obtain ⟨j,w,hw,rfl⟩ := mem_iUnion.mp (ht ▸ hz : z ∈ C.sourceWindow L i)
      have hw' := C.openWindow_subset j hw
      have h1 := hcompare j w hw'
      have h2 := hmarks j w (ball_subset_closedBall (C.compactWindow_subset j hw'))
      change dist (C.model j w : Y) (P i (C.chart j i w) : Y) < a k at h1
      rw [show (e.symm (C.chart j i w) : U) = P i (C.chart j i w) from congrFun hinv _]
      linarith [dist_triangle_left (P i (C.chart j i w) : Y) (F i (C.chart j i w)) (C.model j w)]
    · intro y hy
      obtain ⟨j,z,hz,hzy,_⟩ := htrack y hy
      rw [hzy]
      exact (hbounds j z (closedBall_subset_closedBall (C.inner_lt j).le hz)).trans
        (hB (mem_range_self j))
    intro y hy
    obtain ⟨j,z,hz,hzy,hnear⟩ := htrack y hy
    rw [hzy]
    have hw := hmarks j z (closedBall_subset_closedBall (C.inner_lt j).le hz)
    have hnear' : dist (C.model j z : Y) y < a k := hnear
    linarith [dist_triangle_left (y:Y) (F i (C.chart j i z)) (C.model j z)]
  obtain ⟨σ,hσ,hs⟩ := extraction_forall_of_eventually' fun i => eventually_atTop.mp (hstep i)
  choose e he hP₀ heK hem hallmark hbound hmark using hs
  refine ⟨σ,e,d,hσ,hd,heK,hem,?_,?_,by simpa [a,div_eq_mul_inv] using hallmark,
    ⟨B,hbound⟩,fun D => ?_⟩
  · exact fun _ _ _ hS hθ hc hs hk =>
      H.uniform_C1_fixed_parameter H₂ ho hKL hLO hRic hσ e he hP₀ hS hθ hc hs hk
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hz : Tendsto (fun i => 2*a i) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    filter_upwards [hz.eventually_lt_const hε] with i hi y hy using (hmark i y hy).trans hi
  · filter_upwards [hσ.tendsto_atTop.eventually (hcap D)] with i hi z hz hz' using
      (he i).symm ▸ hi z hz hz'

end DifferentialGeometry.HarmonicRadius
