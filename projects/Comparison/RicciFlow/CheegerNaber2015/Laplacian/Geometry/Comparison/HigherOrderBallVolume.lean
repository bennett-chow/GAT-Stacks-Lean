/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Actual ball-volume constants for the original-domain higher-wedge estimates. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The same dimension-only hyperbolic ratio gives both outer-to-cutoff and
cutoff-to-inner volume bounds, for every intermediate original cutoff support.
Only the original larger ball needs the Ricci lower bound. -/
theorem higher_order_original_ball_volume_constants
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)))
    {K : Set M} (hAK : riemannianBallOf g o (3 / 2) ⊆ K)
    (hKB : K ⊆ riemannianBallOf g o 2) :
    let μ := riemannianVolumeMeasure I M g
    let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
      hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 / 2)
    0 < C ∧ 0 < μ.real (riemannianBallOf g o (3 / 2)) ∧
      μ (riemannianBallOf g o 2) ≠ ⊤ ∧
      μ.real K ≤ C * μ.real (riemannianBallOf g o (3 / 2)) ∧
      μ.real (riemannianBallOf g o 2) ≤ C * μ.real K := by
  let μ := riemannianVolumeMeasure I M g
  let C := hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2 /
    hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (3 / 2)
  have hC : 0 < C := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hR1 : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    apply le_trans _ (hRic x hx v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    norm_num only [one_pow]
    exact neg_le_neg hδ
  have hmass := riemannianBallOf_volume_le_hyperbolic_ratio g hg o
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (3 : ℝ) / 2 ≤ 2) hR1
  have hA := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 3 / 2)
  have hB := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)
  have hKfin : μ K ≠ ⊤ := ne_of_lt ((measure_mono hKB).trans_lt hB.2.lt_top)
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.2) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at hm
  change μ.real (riemannianBallOf g o 2) ≤ C * μ.real (riemannianBallOf g o (3 / 2)) at hm
  exact ⟨hC, ENNReal.toReal_pos hA.1 hA.2, hB.2,
    (measureReal_mono hKB hB.2).trans hm,
    hm.trans (mul_le_mul_of_nonneg_left (measureReal_mono hAK hKfin) hC.le)⟩
end DifferentialGeometry
