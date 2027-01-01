/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMetricChartNash
import RicciFlow.Analysis.Euclidean.LargeBallCutoff
import RicciFlow.Geometry.Metric.EuclideanDistance
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric
import DifferentialGeometry.Geometry.Comparison.BallCapture

/-! # Lower pointed entropy from a captured metric ball in a physical chart -/
noncomputable section
open Set Filter MeasureTheory Real Bamler Manifold DifferentialGeometry TopologicalSpace Metric
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Euclidean
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- A concentration ball near the center of a sufficiently wide almost Euclidean chart
forces almost maximal Nash entropy. Its center can move in the central quarter-chart. -/
theorem exists_physical_ball_chart_nash_tolerance {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) 1, ∀ R₀ : ℝ, ∃ r : ℝ, 0 < r ∧ 8 * R₀ < r ∧
      ∀ (j : ℕ) (s t : physicalWindow j) (hst : s < t),
      (s : ℝ) - 1 ∈ physicalWindow j → ((t : ℝ) - s) ≤ β → ∀ p : S.Space,
      let g := (B.originalSolution j).base.metric
      let K := B.normalizedKernel j
      let ν := conjugateKernelMeasure g K t p s
      let G := scaleMetric ((t : ℝ) - s)⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
      ∀ (U : Opens (Euc 4)) (e : Euc 4 → S.Space), IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ e U →
      InjOn e U → Measurable e → closedBall (0 : Euc 4) (2 * r) ⊆ U →
      (∀ x ∈ closedBall (0 : Euc 4) (2 * r), ∀ v : Euc 4, let D := mfderiv (𝓡 4) (𝓡 4) e x v
        ‖v‖ ^ 2 ≤ (1 + β) * G.inner (e x) D D ∧ G.inner (e x) D D ≤ (1 + β) * ‖v‖ ^ 2) →
      ∀ z ∈ closedBall (0 : Euc 4) (r / 4), 1 - β ≤ ν.real (riemannianBallOf G (e z) R₀) →
        -ε ≤ pointedNashEntropy g K s t p := by
  obtain ⟨β,hβ,H⟩ := B.exists_physical_metric_chart_nash_tolerance hε
  refine ⟨β,hβ,fun R₀ => ?_⟩
  obtain ⟨r,hr,hR,χ,hχ,hχs,hχone,hχ01,hχD⟩ := exists_large_ball_cutoff (Euc 4) (8*R₀) hβ.1
  refine ⟨r,hr,hR,?_⟩
  intro j s t hst hs hτ p g K ν G U e he hi hm hLU hgeom z hz hmass
  let ge := euclideanMetric (E := Euc 4)
  let F := RicciFlow.Geometry.partialDiffeomorphOfInjOnOpen e U.isOpen he hi
  let Z := riemannianClosedBallOf ge z (r / 2)
  have heq : Z = closedBall z (r / 2) := by
    ext x
    change riemannianEDistOf ge z x ≤ ENNReal.ofReal (r/2) ↔ dist x z ≤ r/2
    rw [RicciFlow.Geometry.riemannianEDistOf_euclideanMetric, edist_dist, dist_comm z,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hZT : Z ⊆ closedBall (0 : Euc 4) r := by
    rw [heq]
    intro x hx
    exact (dist_triangle x z 0).trans (by linarith [mem_closedBall.mp hx, mem_closedBall.mp hz])
  have hTL : closedBall (0 : Euc 4) r ⊆ closedBall (0 : Euc 4) (2*r) :=
    closedBall_subset_closedBall (by linarith)
  have hrad := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower ge G F z
    (show 0 < r/2 by positivity) (show (0:ℝ) < 2 by norm_num)
    (show IsCompact Z by rw [heq]; exact isCompact_closedBall _ _) ((hZT.trans hTL).trans hLU)
    (fun x hx v => by
      change ge.inner x v v ≤ (2:ℝ)^2 * G.inner (e x)
        (mfderiv (𝓡 4) (𝓡 4) e x v) (mfderiv (𝓡 4) (𝓡 4) e x v)
      have hv : ge.inner x v v = ‖(show Euc 4 from v)‖^2 :=
        (euclideanMetric_inner x v v).trans (real_inner_self_eq_norm_sq (show Euc 4 from v))
      rw [hv]
      exact (hgeom x (hTL (hZT hx)) v).1.trans (mul_le_mul_of_nonneg_right
        (by linarith [hβ.2]) (metric_inner_self_nonneg _ _ _)))
  have hsub : riemannianBallOf G (e z) R₀ ⊆ e '' closedBall (0 : Euc 4) r := fun x hx =>
    image_mono hZT (hrad (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
  let hK := B.rescaled j s t hst (ordConnected_Ioc.out s.2 t.2)
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl p
  exact H j s t hst hs hτ p U e he hi hm _ _ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    hTL hLU χ (hχ.of_le (by norm_num)) hχs
    (fun x _ => by nlinarith [mul_nonneg (hχ01 x).1 (sub_nonneg.mpr (hχ01 x).2), (hχ01 x).2])
    hχone (fun x _ => (sq_le_sq₀ (norm_nonneg _) hβ.1.le).mpr (hχD x))
    hgeom (hmass.trans (measureReal_mono hsub))
end BryantBlueprint.PhysicalSourceSlabs
