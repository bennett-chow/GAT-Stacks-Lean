/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.GeometricBasedProductProducer
import CheegerColdingNaber.Topology.MetricSpace.ProductLimitFromBallMaps
import CheegerColdingNaber.Geometry.Comparison.CenteredHarmonicDistance
import CheegerColdingNaber.Geometry.Comparison.RicciBoundLimit
import CheegerColdingNaber.Topology.MetricSpace.Pointed
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import CheegerColdingNaber.Topology.MetricSpace.RemotePolesOfLine
import CheegerColdingNaber.Topology.MetricSpace.PointedRecenter
import Mathlib.Tactic

/-! Global metric splitting of complete-manifold Ricci limits containing a line. -/
noncomputable section
universe uM
open Bundle Manifold Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure Tensor0SBundle
open Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Complete-manifold form of CC96 Theorem 6.64 for a line through the limit
basepoint. The global product isometry and proper transverse factor are conclusions. -/
theorem exists_product_isometry_of_based_line_in_ricci_limit
    (hn : 2 ≤ Module.finrank ℝ E)
    (M : ℕ → Type uM) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (S κ : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (S i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) (γ : ℝ → Y)
    (hγ : Isometry γ) (hγ0 : γ 0 = p)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    ∃ (A : Type) (dA : MetricSpace A),
      letI := dA
      ∃ (_ : ProperSpace A) (a : A) (F : Y ≃ᵢ WithLp 2 (ℝ × A)),
        F p = WithLp.toLp 2 ((0 : ℝ), a) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  apply Metric.TendstoPointedGromovHausdorff.exists_real_product_of_eventual_ball_maps M o hlim
  intro R hR ε hε
  exact eventually_exists_based_product_of_pointed_limit_line hn M g hg o S κ hS hκ hRic
    p γ hγ hγ0 hlim hR hε

/-- Complete-manifold form of CC96 Theorem 6.64 for any line in the proper
pointed limit. Recenter the source sequence with bounded displacement, retaining
asymptotically nonnegative Ricci curvature on expanding balls. -/
theorem exists_product_isometry_of_line_in_ricci_limit
    (hn : 2 ≤ Module.finrank ℝ E)
    (M : ℕ → Type uM) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (S κ : ℕ → ℝ) (hS : Tendsto S atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (S i))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) (γ : ℝ → Y)
    (hγ : Isometry γ)
    (hlim :
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace I (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    ∃ (A : Type) (dA : MetricSpace A),
      letI := dA
      ∃ (_ : ProperSpace A) (a : A) (F : Y ≃ᵢ WithLp 2 (ℝ × A)),
        F (γ 0) = WithLp.toLp 2 ((0 : ℝ), a) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  obtain ⟨φ, hφ, x, hxd, hxlim⟩ := hlim.exists_recentered_subsequence (γ 0)
  let D := dist (γ 0) p + 2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let S' : ℕ → ℝ := fun i => S (φ i) - D
  have hS' : Tendsto S' atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(hS.comp hφ.tendsto_atTop).eventually_ge_atTop (b + D)] with i hi
    change b + D ≤ S (φ i) at hi
    dsimp only [S']
    linarith
  have hRic' : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g (φ i)) (riemannianBallOf (g (φ i)) (x i) (S' i))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ (φ i))) := by
    filter_upwards [hφ.tendsto_atTop.eventually hRic, hS'.eventually_gt_atTop 0]
      with i hRi hSi
    apply ricciBoundedBelowOn_mono _ hRi
    intro y hy
    have hSpos : 0 < S (φ i) := by dsimp only [S'] at hSi; linarith
    change edist (x i) y < ENNReal.ofReal (S' i) at hy
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hSi] at hy
    change edist (o (φ i)) y < ENNReal.ofReal (S (φ i))
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hSpos]
    have hxi : dist (x i) (o (φ i)) ≤ D := hxd i
    have ht := dist_triangle (o (φ i)) (x i) y
    rw [dist_comm (o (φ i)) (x i)] at ht
    dsimp only [S'] at hy
    linarith
  exact exists_product_isometry_of_based_line_in_ricci_limit hn
    (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) x S'
    (fun i => κ (φ i)) hS' (hκ.comp hφ.tendsto_atTop) hRic'
    (γ 0) γ hγ rfl hxlim
end DifferentialGeometry
