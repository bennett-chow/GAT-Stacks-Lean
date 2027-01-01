/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.EuclideanLimit
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Tube
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.MovingCenters

/-! # Euclidean two-ball comparison forces arbitrarily small interior Einstein curvature -/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.BonnetMyers Tensor0SBundle
  HarmonicRadius

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A finite, unmarked, Euclidean radius-two comparison and a small invariant Einstein
Ricci norm force arbitrarily small original curvature on the whole closed 3/2-ball. -/
theorem exists_einstein_curvature_tolerance_of_euclidean_closedBall {n : ℕ}
    (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M) (c : ℝ), HasEinsteinConstantOn g univ c →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      ghDistClosedBalls p (0 : Euc n) 2 < ε →
      ∀ q ∈ closedBall p (3 / 2 : ℝ), riemannCurvatureNorm g q < θ := by
  classical
  obtain ⟨d, hd, r, hr, hr1, hcharts⟩ :=
    exists_uniform_interior_chart_radius_of_euclidean_ball.{u} hn 1
  by_contra! hfail
  let t (i : ℕ) := 1 / ((i : ℝ) + 1)
  let ε (i : ℕ) := min (t i) (min 1 (d / 2))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (i : ℕ) : 0 < ε i := lt_min (by dsimp [t]; positivity)
    (lt_min zero_lt_one (half_pos hd))
  have he1 (i : ℕ) : ε i ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hed (i : ℕ) : ε i < d := ((min_le_right ..).trans (min_le_right ..)).trans_lt
    (half_lt_self hd)
  have he0 : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun i => (he i).le) (fun _ => min_le_left ..) ht
  choose M top ch sm sep sepT sig conn g hg p c hE hRic hB q hq hbad using
    fun i => hfail (ε i) (he i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (Euc n) (M i) := ch
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  have hgh : Tendsto (fun i => ghDistClosedBalls (p i) (0 : Euc n) 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hB i).le) he0
  have hc (i : ℕ) : |c i| ≤ 1 :=
    ((hE i).abs_le_of_ricciBound (by omega) (mem_univ (q i)) (hRic i (q i))).trans (he1 i)
  have hχ (i : ℕ) : HasEllipticChart (g i) (1 / 2) 2 (q i) r :=
    hcharts (M i) (g i) (hg i) (p i) (fun z => (hRic i z).trans (he1 i))
      ((hB i).trans (hed i)) (q i) (hq i)
  choose φ hφ using hχ
  have hdim : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have hlow : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    apply Eventually.of_forall
    intro i
    simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) ((n - 1 : ℕ) : ℝ)
      (fun z => (hRic i z).trans ((he1 i).trans hdim))
  obtain ⟨ψ, hψ, Y, dY, pr, y, hlim⟩ :=
    exists_pointed_limit_of_eventual_ricci_lower M g hg q (q := 1) zero_le_one hlow
  obtain ⟨J, _⟩ := exists_euclidean_ball_of_interior_moving_center_limit (by omega : 0 < n)
    (fun i => M (ψ i)) (fun i => g (ψ i)) (fun i => hg (ψ i)) (fun i => p (ψ i))
    (fun i => q (ψ i)) y (hgh.comp hψ.tendsto_atTop) (Eventually.of_forall fun i => hq (ψ i)) hlim
  obtain ⟨σ, _, hK⟩ := exists_curvature_tendsto_zero_of_euclidean_limit_ball hr1
    (fun i => hφ (ψ i)) (fun i => (hE (ψ i)).mono (subset_univ _)) (fun i => hc (ψ i))
    (he0.comp hψ.tendsto_atTop) (fun i z => hRic (ψ i) (φ (ψ i) z)) y (by norm_num) J hlim
  obtain ⟨i, hi⟩ := (hK.eventually_lt_const hθ).exists
  exact (not_lt_of_ge (hbad (ψ (σ i)))) hi

end DifferentialGeometry
