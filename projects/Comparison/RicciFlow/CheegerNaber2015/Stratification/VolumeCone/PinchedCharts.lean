/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedPairs
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.LimitDilations
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.LimitChart
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ShrinkingCompactness
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.UnscaleChart

/-! Recognition of the original pinched smooth balls as centered almost metric cones. -/

noncomputable section

open Manifold Filter Set MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
/-- At every fixed accuracy an original pinched sequence has a subsequence of genuine
based charts at its original radii, obtained by recognizing its actual proper pointed limit. -/
theorem exists_subsequence_based_cone_charts_of_pinched_window (hn : 2 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {s : ℕ → ℝ≥0} (hs : ∀ i, 0 < s i) (hs₁ : ∀ i, (s i : ℝ) ≤ 1)
    {L δ : ℕ → ℝ} (htlim : Tendsto (fun i => (s i : ℝ)) atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (o i) (L i * (s i : ℝ)) -
      logVolumeRatio (g i) 1 (o i) ((s i : ℝ) / L i) ≤ δ i)
    {ε : ℝ} (hε : 0 < ε) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ j in atTop, HasBasedConeChart 0 ε (s (φ j)) (o (φ j)) := by
  let t := fun i => (s i : ℝ)
  have ht i : 0 < t i := hs i
  obtain ⟨P, hr, hpairs⟩ := exists_uniform_radial_pairs_of_pinched_window M hn g hg hRic o ht htlim
    hL hδlim hpin
  obtain ⟨φ, hφ, Y, mY, pY, p, h⟩ := exists_pointed_limit_at_scales M (by omega) g hg hRic o ht hs₁
  let : ∀ i, MetricSpace (M i) := fun i => (g i).metricSpaceAtScale (t i) (ht i)
  have H := hasApproximateDilations_of_forward_reverse o P hr hpairs
  have Hφ := H.comp hφ.tendsto_atTop
  have hcone := h.eventually_hasBasedConeChart_of_dilations (h.coneDilationsOfApproximate Hφ) hε
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hcone] with j hj
  let : TopologicalSpace.MetrizableSpace (M (φ j)) := Manifold.metrizableSpace (𝓡 n) (M (φ j))
  let : PseudoMetricSpace (M (φ j)) := (g (φ j)).toPseudoMetricSpace
  let : MetricSpace (M (φ j)) := .ofT0PseudoMetricSpace _
  exact HasBasedConeChart.of_rescaled_unit (hs (φ j)) hj

end DifferentialGeometry
