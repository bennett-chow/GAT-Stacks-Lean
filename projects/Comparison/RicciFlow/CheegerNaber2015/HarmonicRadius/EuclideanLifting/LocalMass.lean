/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance

/-! # Uniform conditional volume at any interior moving center of the splitting ball -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal ProbabilityTheory Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]
local notation "E" => Coordinates n

theorem riemannianBallOf_subset_of_center_mem (g : SmoothRiemannianMetric (𝓡 n) M)
    {p x : M} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ riemannianBallOf g p a) :
    riemannianBallOf g x b ⊆ riemannianBallOf g p (a + b) := by
  intro y hy
  apply (riemannianEDistOf_triangle g p x y).trans_lt
  rw [ENNReal.ofReal_add ha hb]
  exact ENNReal.add_lt_add hx hy

variable [NeZero (Module.finrank ℝ (Coordinates n))] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem cond_volume_moving_ball_ge (g : SmoothRiemannianMetric (𝓡 n) M)
    (hg : RiemannianMetricComplete g) (p x : M) (hx : x ∈ riemannianBallOf g p 4)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ENNReal.ofReal (hyperbolicRadialVolume 1 (n - 1) b / hyperbolicRadialVolume 1 (n - 1) 12) ≤
      (riemannianVolumeMeasure (𝓡 n) M g)[|riemannianBallOf g p 8] (riemannianBallOf g x b) := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let V := hyperbolicRadialVolume 1 (n - 1)
  have hV : 0 < V b := hyperbolicRadialVolume_pos (by norm_num) hb
  have hW : 0 < V 12 := hyperbolicRadialVolume_pos (by norm_num) (by norm_num)
  have hp : p ∈ riemannianBallOf g x 4 := by
    change riemannianEDistOf g x p < _
    rwa [riemannianEDistOf_comm]
  have hsub : riemannianBallOf g p 8 ⊆ riemannianBallOf g x 12 := by
    convert riemannianBallOf_subset_of_center_mem g (by norm_num : 0 ≤ (4 : ℝ))
      (by norm_num : 0 ≤ (8 : ℝ)) hp using 1
    norm_num
  have hsub' : riemannianBallOf g x b ⊆ riemannianBallOf g p 8 :=
    (riemannianBallOf_subset_of_center_mem g (by norm_num : 0 ≤ (4 : ℝ)) hb.le hx).trans
      (riemannianBallOf_mono _ _ (by linarith))
  have hbig : μ (riemannianBallOf g p 8) ≤ ENNReal.ofReal (V 12 / V b) *
      μ (riemannianBallOf g x b) := by
    apply (measure_mono hsub).trans
    have hd := riemannianBallOf_volume_le_hyperbolic_ratio g hg x (by norm_num : 0 ≤ (1 : ℝ))
      hb (by linarith : b ≤ 12) (fun y _ v => by
        simpa only [Coordinates, finrank_euclideanSpace_fin, one_pow, mul_neg, mul_one]
          using hRic y v)
    simpa only [V, μ, Coordinates, finrank_euclideanSpace_fin] using hd
  have hmul : ENNReal.ofReal (V b / V 12) * ENNReal.ofReal (V 12 / V b) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg hV.le hW.le)]
    rw [div_mul_div_cancel₀ hW.ne', div_self hV.ne', ENNReal.ofReal_one]
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg p (by norm_num : (0 : ℝ) < 8)
  have hm : (μ (riemannianBallOf g p 8))⁻¹ * μ (riemannianBallOf g p 8) = 1 :=
    ENNReal.inv_mul_cancel hmass.1 hmass.2
  have hsmall : ENNReal.ofReal (V b / V 12) * μ (riemannianBallOf g p 8) ≤
      μ (riemannianBallOf g x b) :=
    (mul_le_mul' le_rfl hbig).trans_eq (by rw [← mul_assoc, hmul, one_mul])
  have hms : MeasurableSet (riemannianBallOf g p 8) :=
    (isOpen_lt (continuous_riemannianEDist g p) continuous_const).measurableSet
  rw [ProbabilityTheory.cond_apply hms, inter_eq_right.mpr hsub']
  calc
    ENNReal.ofReal (V b / V 12) = (μ (riemannianBallOf g p 8))⁻¹ *
        (ENNReal.ofReal (V b / V 12) * μ (riemannianBallOf g p 8)) := by
          rw [mul_left_comm, hm, mul_one]
    _ ≤ _ := mul_le_mul' le_rfl hsmall

end DifferentialGeometry.HarmonicRadius
