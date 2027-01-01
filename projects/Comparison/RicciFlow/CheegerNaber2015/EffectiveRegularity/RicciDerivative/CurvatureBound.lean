import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.MetricHessian
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.CurvatureBound

/-! # An intrinsic curvature bound on harmonic charts with bounded first Ricci jet -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n

universe u
private structure RicciJetChart (n : ℕ) (m L N D : ℝ) where
  M : Type u
  [top : TopologicalSpace M]
  [atlas : ChartedSpace (Coordinates n) M]
  [manifold : IsManifold (𝓡 n) ∞ M]
  [separated : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  g : SmoothRiemannianMetric (𝓡 n) M
  p : M
  φ : OpenPartialHomeomorph (Coordinates n) M
  chart : IsEllipticChart g m L p 1 φ
  bounds : HasRicciJetBoundOn g (φ '' ball 0 1) N D

attribute [local instance] RicciJetChart.top RicciJetChart.atlas RicciJetChart.manifold
  RicciJetChart.separated RicciJetChart.sigmaCompact

private theorem exists_uniform_ricciJet_chart_curvature [NeZero (Module.finrank ℝ (Coordinates n))]
    (m L N D : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ H : RicciJetChart.{u} n m L N D,
      riemannCurvatureNorm H.g H.p ≤ C := by
  classical
  by_contra! hfail
  choose S hS using fun j : ℕ => hfail (j+1) (by positivity)
  have hcomp (i j : Idx) : ∃ D : ℝ≥0, ∀ s,
      ‖fderiv ℝ (fderiv ℝ ((S s).chart.chart.covariant i j)) (0 : E)‖ ≤ D := by
    obtain ⟨t, ht, _, D, hD⟩ := exists_covariant_hessian_bounds_of_ricciJet (by norm_num)
      (fun s => (S s).chart) (fun s => (S s).bounds)
      (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) i j
    exact ⟨D, fun s => (hD s).1 0 (mem_closedBall_self ht.le)⟩
  choose D hD using hcomp
  let K := ∑ i, ∑ j, D i j
  have hK (i j : Idx) : D i j ≤ K :=
    (Finset.single_le_sum (f := D i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, D l k) (fun _ _ => zero_le) (Finset.mem_univ i))
  let A := coordinateInverseBound n m
  let C := (n : ℝ) ^ 5 * A ^ 2 * coordinateMetricBound n L *
    (24 * n ^ 3 * A ^ 2 * (coordinateJetBound n / 1) ^ 2 +
      6 * n * A * ((K : ℝ) * modelBasisBound n ^ 2))
  obtain ⟨s, hs⟩ := exists_nat_gt C
  let z : coordinateBall n 1 := ⟨0, mem_ball_self zero_lt_one⟩
  have hcurv : riemannCurvatureNorm (S s).g ((S s).φ z) ≤ C :=
    IsEllipticChart.curvature_le_of_covariantHessian (S s).chart z K.coe_nonneg
      (fun i j => (hD i j s).trans (by exact_mod_cast hK i j))
  rw [show (S s).φ z = (S s).p from (S s).chart.chart.center] at hcurv
  linarith [hS s]

/-- The curvature bound is fixed before the choice of manifold or harmonic chart. -/
theorem exists_curvature_bound_of_unit_ricciJet_chart [NeZero (Module.finrank ℝ (Coordinates n))]
    (m L N D : ℝ) : ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
        (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) (φ : OpenPartialHomeomorph (Coordinates n) M),
        IsEllipticChart g m L p 1 φ → HasRicciJetBoundOn g (φ '' ball 0 1) N D →
          riemannCurvatureNorm g p ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_uniform_ricciJet_chart_curvature.{u} (n := n) m L N D
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g p φ H hJ
  exact h ⟨M, g, p, φ, H, hJ⟩

end DifferentialGeometry.HarmonicRadius
