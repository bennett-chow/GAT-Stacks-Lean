import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.Restriction
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.Opposites
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.Rescale
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.AllCharts

/-! # The unmarked rank-zero cone test in dimensions two and three -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The radius-two closed balls in this hypothesis have no prescribed center
correspondence. The radius-two Euclidean comparison retains exactly those ambient distances. -/
theorem exists_euclidean_closedBall_tolerance_of_low_dimensional_unmarked_cone {n : ℕ}
    (hn : 2 ≤ n) (hn₃ : n ≤ 3) {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      IsQuantitativelySymmetric 0 δ 2 p → ghDistClosedBalls p (0 : Euc n) 2 < ε := by
  obtain ⟨r, hr, hr₁, H⟩ := exists_uniform_harmonic_chart_of_dimension_le_three
    (by omega : 0 < n) hn₃ hv
  obtain ⟨d, hd, Hs⟩ := exists_euclidean_tolerance_of_small_based_cone hn hn₃ hv
    (show 0 < ε / 8 by positivity)
  let t := r / 1000
  have ht : 0 < t := div_pos hr (by norm_num)
  have ht₁ : t ≤ 1 / 10 := by dsimp [t]; linarith
  let s : ℝ≥0 := ⟨t / 100, by positivity⟩
  have hs : 0 < (s : ℝ) := div_pos ht (by norm_num)
  have hs₁ : (s : ℝ) ≤ 1 := by change t / 100 ≤ 1; linarith
  let δ := min (t / 8000) (min (d * s / 1000) (ε * s / 10000))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδt : δ ≤ t / 8000 := min_le_left ..
  have hδd : δ ≤ d * s / 1000 := (min_le_right ..).trans (min_le_left ..)
  have hδε : δ ≤ ε * s / 10000 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hsym
  obtain ⟨Z, dZ, cZ, hcone⟩ := hsym
  let o := (SplitCone.vertex : SplitCone 0 Z)
  have hfull : ghDistClosedBalls p o 2 < 2 * δ := by simpa [o, mul_comm] using hcone
  obtain ⟨F, hFd, hFn⟩ := exists_closedBall_approximation_of_ghDistClosedBalls_lt
    (ghDistClosedBalls_comm p o 2 ▸ hfull)
  let O : closedBall o (2 : ℝ) := ⟨o, mem_closedBall_self (by norm_num)⟩
  let q := (F O).val
  have hVr : v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) := by
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 n) M g) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
    have hb : riemannianBallOf g p 1 = ball p 1 :=
      riemannianBallOf_eq_toPseudoMetricSpace_ball g p 1
    rw [hb] at hvol ⊢
    simpa only [ENNReal.toReal_ofReal hv.le, Measure.real] using
      ENNReal.toReal_mono measure_ball_ne_top hvol
  obtain ⟨φ, hφ⟩ := H M g hg p hRic hVr p (by
    change riemannianEDistOf g p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]; norm_num)
  let e := 2 * (2 * δ)
  have hp : dist q p ≤ 2 - t / 20 := SplitCone.coneDilations.dist_image_vertex_le_of_opposites
    ht ht₁ (show e ≤ t / 1000 by dsimp [e]; linarith) F hFd hFn (by
      intro x hx
      exact hφ.chart.exists_approximate_opposite hn₃ x (by dsimp [t] at hx; linarith))
  obtain ⟨f, hf⟩ := exists_based_approximation_at_tip_image SplitCone.coneDilations hs hs₁
    (show 0 ≤ e by dsimp [e]; positivity) (by change 5 * (2 * (2 * δ)) ≤ t / 100; linarith)
    F hFd hFn (by change dist q p + 2 * (t / 100) ≤ 2; linarith)
  have htest : HasBasedConeChart 0 d s q :=
    ⟨Z, dZ, cZ, f, hf.mono (by change 25 * (2 * (2 * δ)) ≤ d * s; linarith)⟩
  have hsmall := Hs M g hg p q hRic hvol (hp.trans (by linarith)) s hs hs₁ htest
  have hm : ghDistClosedBalls o (0 : Euc n) s ≤ (25 * e / 2 + 25 * e) + (ε / 8) * s :=
    (ghDistClosedBalls_triangle o q (0 : Euc n) s).trans
      (add_le_add hf.ghDistClosedBalls_le hsmall.le)
  have hc : 0 < (s : ℝ) / 2 := half_pos hs
  let j := SplitCone.dilationEquiv 0 Z ((s : ℝ) / 2) hc
  have heq := ghDistClosedBalls_euclidean_similarity (E := Euc n) hc j
    (SplitCone.dist_dilate _ hc) o 2 s (by change _ = _ * 2; ring)
  have hjo : j o = o := SplitCone.dilate_vertex _ _
  rw [hjo] at heq
  rw [heq] at hm
  have hmodel : ghDistClosedBalls o (0 : Euc n) 2 < ε / 2 := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    dsimp only [e] at hm
    nlinarith only [hm, hδε, mul_pos hε hs]
  apply (ghDistClosedBalls_triangle p o (0 : Euc n) 2).trans_lt
  linarith [mul_le_of_le_one_right hε.le hs₁]

end DifferentialGeometry
