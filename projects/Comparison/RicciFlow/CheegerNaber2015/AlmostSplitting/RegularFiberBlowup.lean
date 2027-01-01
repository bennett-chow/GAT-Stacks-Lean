/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.WeightedFiberLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.ProductLimitCharts
import RicciFlow.CheegerNaber2015.AlmostSplitting.MetricChartAtlas

/-!
# A Euclidean bi-Lipschitz atlas for the Section 5.2 minimizing-fiber blowup

Charts on the rescaled exact good slices yield a uniform atlas on the
whole ambient product limit, on the very subsequence realizing the original
unit-ball fiber convergence. This gives the topological manifold and
metric chart conclusions at this stage of the argument.
-/

noncomputable section

open Manifold Set Metric Matrix WithLp Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- On the original weighted-fiber blowup, all points of the ambient product
have genuine Euclidean n-dimensional charts, with uniform Lipschitz bounds
in each direction and ball domains of one fixed positive radius. -/
theorem exists_bilipschitz_manifold_product_blowup_of_normalized_fiber_centers
    {n k : ℕ} (hn : 2 ≤ n) {m L : ℝ} (hm : 0 < m)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    {ε t h : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (ht : ∀ i, 0 < t i)
    (hth : ∀ i, t i ≤ h i) (hh : Tendsto h atTop (𝓝 0))
    (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) ρ)
    (hs : ∀ i, s i ∈ G i) (hxs : ∀ i, euclideanTuple (u i) (x i) = s i)
    (hc : ∀ i, IsNormalizedFiberCenter (fun G => HarmonicRadius.ellipticHarmonicRadius G m L)
      (g i) (euclideanTuple (u i)) (s i) (x i) (t i) (h i) (ht i)) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    let C := Real.toNNReal (max L (4 / m))
    let r := min ((1 / 2) / 2 * m) (((1 / 2) / 2) / (C + 1))
    ∃ A : ℕ → Matrix (Fin k) (Fin k) ℝ,
      (∀ i, IsUnit (A i) ∧ (A i).IsLowerTriangular ∧ ∀ j, 0 < A i j j) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z)
        (b : Z) (V : Z → Euc k), LipschitzWith 1 V ∧ ∃ hb : V b = 0,
        TendstoPointedGromovHausdorffWithCoordinates (fun i => M (φ i)) (fun i => x (φ i)) b
          (fun i => euclideanTuple (normalizedFiberTuple (u (φ i)) (s (φ i)) (t (φ i)) (A (φ i))))
          V ∧ ProperSpace {z : Z // V z = 0} ∧ PathConnectedSpace {z : Z // V z = 0} ∧
        (∃ e : Z ≃ᵢ WithLp 2 (Euc k × {z : Z // V z = 0}),
          e b = toLp 2 (0, ⟨b, hb⟩) ∧ ∀ z, (e z).fst = V z) ∧
        (∃ atlas : ChartedSpace (Euc n) Z, ∀ z, (atlas.chartAt z).source = ball z r ∧
          atlas.chartAt z z = 0 ∧ LipschitzOnWith C (atlas.chartAt z) (atlas.chartAt z).source ∧
          LipschitzOnWith C (atlas.chartAt z).symm (atlas.chartAt z).target) ∧
        TendstoPointedGromovHausdorff (fun i => {y : M (φ i) //
          y ∈ riemannianBallOf (g (φ i)) (p (φ i)) 1 ∧ euclideanTuple (u (φ i)) y = s (φ i)})
          (fun i => ⟨x (φ i), riemannianBallOf_mono _ _ hρ1.le (hx (φ i)), hxs (φ i)⟩)
          (⟨b, hb⟩ : {z : Z // V z = 0}) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  have hx1 (i : ℕ) := riemannianBallOf_mono (g i) (p i) hρ1.le (hx i)
  have ht0 := squeeze_zero (fun i => (ht i).le) hth hh
  obtain ⟨A, hA, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hproper, hpath, ⟨e, he, hp⟩, hfib⟩ :=
    exists_product_blowup_of_normalized_fiber_centers hn hm M g hg p x hRic u s G hε ht hth hh hG
      hρ hρ1 hx hs hxs hc
  let : ProperSpace {z : Z // V z = 0} := hproper
  let : PathConnectedSpace {z : Z // V z = 0} := hpath
  have hz (i : ℕ) : euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i)) (x i) = 0 :=
    PiLp.ext ((normalizedFiberTuple_zero_iff (u i) (s i) (ht i) (hA i).1 _).mpr (hxs i))
  have hcharts := hcoord.admitsEuclideanMetricChart_everywhere e ⟨b, hb⟩ he hp
    (fun i => hz (φ i)) (a := (1 / 2) / 2) (A := 1 / 2) (ρ := (1 / 2) / 2 * m)
    (by norm_num) (by norm_num) (by positivity) (fun K => hφ.tendsto_atTop.eventually
      (eventually_continuousOn_normalized_good_fibers M g p x u s G A ht ht0 hG hx1 hs hxs K))
    (fun K => hφ.tendsto_atTop.eventually (eventually_metric_charts_at_weighted_fiber_centers
      M g x u s A (fun i => (hA i).1) ht hh hc K))
  exact ⟨A, hA, φ, hφ, Z, dZ, pZ, b, V, hV, hb, hcoord, hproper, hpath, ⟨e, he, hp⟩,
    exists_chartedSpace_of_euclideanMetricCharts (by norm_num) (by norm_num)
      (by positivity) hcharts, hfib⟩

end DifferentialGeometry
