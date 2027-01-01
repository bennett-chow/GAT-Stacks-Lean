/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialRatios

/-! A vanishing volume drop at shrinking scales determines the original radial volume profile. -/

noncomputable section

open Manifold MeasureTheory Filter Set
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open BonnetMyers DifferentialGeometry.Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The mass in every fixed relative ball, normalized by the mass in any other fixed
positive relative ball, tends to the Euclidean power ratio. The centers and smooth metrics
may vary, and the limiting density at the center need not be the Euclidean density. -/
theorem tendsto_ball_volume_ratio_of_pinched_window (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (x : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (x i) (L i * t i) -
      logVolumeRatio (g i) 1 (x i) (t i / L i) ≤ δ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
        (riemannianBallOf (g i) (x i) (t i * b)) /
      (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
        (riemannianBallOf (g i) (x i) (t i * a))) atTop (𝓝 ((b / a) ^ n)) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (Nat.ne_of_gt hn)⟩
  let D := fun i => logVolumeRatio (g i) 1 (x i) (t i * a) -
    logVolumeRatio (g i) 1 (x i) (t i * b)
  have hmem (c : ℝ) (hc : 0 < c) :
      ∀ᶠ i in atTop, t i * c ∈ Icc (t i / L i) (L i * t i) := by
    filter_upwards [hL.eventually_ge_atTop c, hL.eventually_ge_atTop c⁻¹] with i h₁ h₂
    have hi := ht i
    have hpos : 0 < L i := hc.trans_le h₁
    have hh := (inv_le_iff_one_le_mul₀ hc).mp h₂
    exact ⟨(div_le_iff₀ hpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hh hi.le]),
      (mul_le_mul_of_nonneg_left h₁ hi.le).trans_eq (mul_comm _ _)⟩
  have hd : Tendsto D atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hδlim
    filter_upwards [hL.eventually_ge_atTop 1, hmem a ha, hmem b hb] with i hli hai hbi
    rw [Real.norm_eq_abs]
    exact abs_logVolumeRatio_sub_le_of_window (g i) (hg i) (x i)
      (by simpa only [finrank_euclideanSpace_fin] using hRic i)
      (div_pos (ht i) (zero_lt_one.trans_le hli)) hai hbi (hpin i)
  have he := (Real.continuous_exp.tendsto 0).comp hd
  have hmodel := tendsto_modelVolume_ratio_at_shrinking_scales hn ha hb.le (Eventually.of_forall ht)
    htlim
  have H := hmodel.mul he
  simp only [Real.exp_zero, mul_one] at H
  apply H.congr'
  refine Eventually.of_forall fun i => ?_
  simpa only [D, Function.comp_apply, finrank_euclideanSpace_fin] using
    (ball_volume_ratio_eq_model_mul_exp_log_drop (g i) (hg i) (x i)
      (mul_pos (ht i) ha) (mul_pos (ht i) hb)).symm

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
