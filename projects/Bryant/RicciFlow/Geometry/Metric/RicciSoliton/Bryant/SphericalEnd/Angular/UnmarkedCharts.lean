/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ChartConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
import DifferentialGeometry.Topology.SigmaCompactOpen

/-! # Intrinsic norm bounds from moving local charts on the levels

In Zhao–Zhu, §2.2, estimates on a rescaled level preceding interpolation are
intrinsic. A smooth chart centered at one point of each level suffices to bound
its tensor jets there. The charts can vary with both height and center.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, E₃)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold I₃ ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "MetricOn" => SmoothRiemannianMetric I₃
local notation "TwoM" => Tensor0SField (I := I₃) (M := M) (n := ∞) 2
local notation "TwoV" => Tensor0SField (I := I₃) (M := E₃) (n := ∞) 2

/-- A chart onto an open subset of the given level manifold. Its domain is
Euclidean three-space, which may be mapped onto a finite coordinate ball. -/
structure CenteredLevelChart (q : M) where
  domain : TopologicalSpace.Opens M
  chart : E₃ ≃ₘ⟮I₃, I₃⟯ domain
  center : (chart 0 : M) = q

namespace CenteredLevelChart
variable {q : M} (e : CenteredLevelChart q)

/-- The level metric in the actual local parametrization. -/
def pullMetric (g : MetricOn M) : MetricOn E₃ :=
  DifferentialGeometry.Diffeomorph.pullbackMetricCross (g.restrictOpen e.domain) e.chart

/-- The level tensor in the same local parametrization. -/
def pullTensor (A : TwoM) : TwoV :=
  pullbackTensor02FieldCross e.chart (restrictOpen0S 2 (V := e.domain) A)

theorem jetNorm_at_center (g : MetricOn M) (A : TwoM) (j : ℕ) :
    tensor02CovDerivNormWith j (e.pullTensor A) (e.pullMetric g) (e.pullMetric g) 0 =
      tensor02CovDerivNormWith j A g g q := by
  let : SigmaCompactSpace e.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I₃ e.domain.isOpen)
  rw [pullTensor, pullMetric, tensor02CovDerivNormWith_pullbackTensor02FieldCross,
    tensor02CovDerivNormWith_restrictOpen0S, e.center]

end CenteredLevelChart

/-- Ordinary chart component of a field on the common three-dimensional domain. -/
def centeredTensorComponent (A : TwoV) (slots : Fin 2 → CoordinateIdx (𝕜 := ℝ) E₃)
    (y : E₃) : ℝ :=
  A ((extChartAt I₃ (0 : E₃)).symm y)
    (fun j => chartBasisVecFiber (I := I₃) 0 (slots j) ((extChartAt I₃ (0 : E₃)).symm y))

/-- Smooth convergence of metric and tensor coefficients in a neighborhood
of the recentered origin. Neither the chart domains nor the centers on the
original level manifold are fixed. -/
structure MovingLevelConvergence (g : ℕ → MetricOn M) (A : ℕ → TwoM) (q : ℕ → M) where
  charts : ∀ i, CenteredLevelChart (q i)
  metricLimit : MetricOn E₃
  tensorLimit : TwoV
  window : Set E₃
  open_window : IsOpen window
  in_chart : window ⊆ (extChartAt I₃ (0 : E₃)).target
  contains_center : (extChartAt I₃ (0 : E₃)) 0 ∈ window
  gram : ∀ i j : CoordinateIdx (𝕜 := ℝ) E₃, MapCInfConvergenceOnCompacts window
    (fun n => chartGramOnE (I := I₃) ((charts n).pullMetric (g n)) 0 i j)
    (chartGramOnE (I := I₃) metricLimit 0 i j)
  tensor : ∀ slots, MapCInfConvergenceOnCompacts window
    (fun n => centeredTensorComponent ((charts n).pullTensor (A n)) slots)
    (centeredTensorComponent tensorLimit slots)

/-- Convergence in centered charts gives convergence of the intrinsic norm in
the original metric at the actual moving points for every derivative order. -/
theorem MovingLevelConvergence.tendsto_jetNorm {g : ℕ → MetricOn M} {A : ℕ → TwoM}
    {q : ℕ → M} (h : MovingLevelConvergence g A q) (j : ℕ) :
    Tendsto (fun i => tensor02CovDerivNormWith j (A i) (g i) (g i) (q i)) atTop
      (𝓝 (tensor02CovDerivNormWith j h.tensorLimit h.metricLimit h.metricLimit 0)) := by
  let z := extChartAt I₃ (0 : E₃) 0
  have hz : (extChartAt I₃ (0 : E₃)).symm z = 0 :=
    (extChartAt I₃ (0 : E₃)).left_inv (mem_extChartAt_source _)
  have hn := tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
    (fun i => (h.charts i).pullMetric (g i)) h.metricLimit
    (fun i => (h.charts i).pullTensor (A i)) h.tensorLimit (0 : E₃)
    h.open_window h.in_chart h.gram h.tensor (isCompact_singleton (x := z))
    (singleton_subset_iff.mpr h.contains_center) (fun _ => z)
    (fun _ => mem_singleton _) (mem_singleton _) tendsto_const_nhds j
  simpa only [hz, CenteredLevelChart.jetNorm_at_center] using hn

/-- If every sequence of recentered angular charts at escaping heights has a
smooth subsequential limit, each intrinsic tensor derivative is uniformly
bounded over all centers at all sufficiently large heights. -/
theorem eventually_jetNorm_bounded_of_moving_charts (g : ℝ → MetricOn M) (A : ℝ → TwoM)
    (hc : ∀ (s : ℕ → ℝ), Tendsto s atTop atTop → ∀ q : ℕ → M,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Nonempty (MovingLevelConvergence
        (fun i => g (s (σ i))) (fun i => A (s (σ i))) (fun i => q (σ i)))) (j : ℕ) :
    ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ q, tensor02CovDerivNormWith j (A s) (g s) (g s) q ≤ B := by
  by_contra hn
  have hbad (n : ℕ) : ∃ s ≥ (n : ℝ), ∃ x : M,
      (n : ℝ) < tensor02CovDerivNormWith j (A s) (g s) (g s) x := by
    by_contra! h
    exact hn ⟨n, Nat.cast_nonneg _, (eventually_ge_atTop (n : ℝ)).mono fun s hs => h s hs⟩
  choose s hs q hq using hbad
  obtain ⟨σ, hσ, ⟨h⟩⟩ := hc s (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop) q
  have hb := (h.tendsto_jetNorm j).eventually_lt_const (lt_add_one _)
  have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  have hh := hi.eventually_ge_atTop
    (tensor02CovDerivNormWith j h.tensorLimit h.metricLimit h.metricLimit 0 + 1)
  obtain ⟨i, hi', hj⟩ := (hb.and hh).exists
  exact (not_lt_of_ge hj) ((hq (σ i)).trans hi')

end BryantBlueprint.SphericalEnd
