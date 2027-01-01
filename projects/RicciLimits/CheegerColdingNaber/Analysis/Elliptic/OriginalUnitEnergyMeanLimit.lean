/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalUnitEnergyMean

/-! Actual normalized original-ball energy convergence on varying manifolds. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The actual normalized B1 energy converges to one from the original B2
squared errors and local Ricci bounds, with no energy-convergence assumption. -/
theorem tendsto_original_unit_ball_mean_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (δ : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (δ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    Tendsto (fun i =>
      (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1))
      atTop (𝓝 1) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hGi hG
  let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 1
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcut : 0 < min 1 (ε / (C + 1)) := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hδzero.eventually (gt_mem_nhds hcut)] with i hi
  have hi1 : δ i ≤ 1 := hi.le.trans (min_le_left _ _)
  have hiε : δ i * (C + 1) < ε :=
    (lt_div_iff₀ (by positivity : 0 < C + 1)).mp (hi.trans_le (min_le_right _ _))
  have hb := (abs_original_unit_ball_mean_energy_sub_one_le
    (g i) (hg i) (o i) (hδ i) hi1 (hRic i) (hu i) (hGi i) (hG i)).2
  rw [Real.dist_eq]
  apply hb.trans_lt
  change C * δ i < ε
  nlinarith [hδ i]
end DifferentialGeometry
