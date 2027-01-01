/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedProfile
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialMoment

/-! Actual ball-average quadratic radial cutoffs along sequences with pinched volume ratios. -/

noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Integral.Measure BonnetMyers

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- Averaging 1−(distance/radius)² on the actual ball gives the Euclidean value 2/(n+2)
in a pinched sequence. The volume ratios may converge to a density smaller than one. -/
theorem tendsto_average_radial_tent_of_pinched_window (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (x : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (x i) (L i * t i) -
      logVolumeRatio (g i) 1 (x i) (t i / L i) ≤ δ i)
    {R : ℝ} (hR : 0 < R) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
    let U := fun i => riemannianBallOf (g i) (x i) (t i * R)
    Tendsto (fun i => (∫ y in U i, 1 - ((riemannianEDistOf (g i) (x i) y).toReal /
        (t i * R)) ^ 2 ∂μ i) / (μ i).real (U i)) atTop (𝓝 (2 / ((n : ℝ) + 2))) := by
  intro μ U
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using Nat.ne_of_gt hn⟩
  let B (i : ℕ) (s : ℝ) := riemannianBallOf (g i) (x i) (t i * (R * s))
  let v := fun i => (μ i).real (U i)
  let ν := fun i => (μ i).restrict (U i)
  let r (i : ℕ) (y : M i) := (riemannianEDistOf (g i) (x i) y).toReal / (t i * R)
  have hmeas (i : ℕ) : Measurable (r i) :=
    ((continuous_riemannianEDist (g i) (x i)).measurable.ennreal_toReal).div_const _
  have hU (i : ℕ) : MeasurableSet (U i) :=
    (isOpen_lt (continuous_riemannianEDist (g i) (x i)) continuous_const).measurableSet
  have hfin (i : ℕ) : IsFiniteMeasure (ν i) := by
    let : IsFiniteMeasureOnCompacts (μ i) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    apply isFiniteMeasure_restrict.mpr
    apply LT.lt.ne
    exact (measure_mono (μ := μ i) (s := U i) (t := riemannianClosedBallOf (g i) (x i) (t i * R))
      (fun y hy => (show riemannianEDistOf (g i) (x i) y < ENNReal.ofReal (t i * R) from hy).le)
      ).trans_lt ((hg i).closedEBall_isCompact _ _).measure_lt_top
  let (i : ℕ) : IsFiniteMeasure (ν i) := hfin i
  have htr (i : ℕ) : 0 < t i * R := mul_pos (ht i) hR
  have hv (i : ℕ) : 0 < v i := riemannianBall_volume_real_pos (g i) (hg i) (x i) (htr i)
  have hrU (i : ℕ) {y : M i} (hy : y ∈ U i) : r i y ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg ENNReal.toReal_nonneg (htr i).le
    · apply (div_le_one (htr i)).mpr
      exact (ENNReal.toReal_lt_of_lt_ofReal hy).le
  let F (i : ℕ) (s : ℝ) := (ν i).real {y | r i y < s} / v i
  have hmono (i : ℕ) : Monotone (F i) := fun a b hab => by
    apply div_le_div_of_nonneg_right _ (hv i).le
    exact measureReal_mono (fun _ hy => lt_of_lt_of_le hy hab)
  have hid (i : ℕ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
      (ν i).real {y | r i y < s} = (μ i).real (B i s) := by
    have hset : {y | r i y < s} = B i s := by
      ext y
      change (riemannianEDistOf (g i) (x i) y).toReal / (t i * R) < s ↔
        riemannianEDistOf (g i) (x i) y < ENNReal.ofReal (t i * (R * s))
      rw [div_lt_iff₀ (htr i), ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)]
      rw [show s * (t i * R) = t i * (R * s) by ring]
    rw [show (ν i).real {y | r i y < s} = ((ν i) {y | r i y < s}).toReal from rfl]
    change ((μ i).restrict (U i) {y | r i y < s}).toReal = _
    rw [Measure.restrict_apply (measurableSet_lt (hmeas i) measurable_const), hset,
      inter_eq_left.mpr (riemannianBallOf_mono (g i) (x i) (by
        nlinarith only [mul_le_mul_of_nonneg_left hs.2 (htr i).le] : t i * (R * s) ≤ t i * R))]
    rfl
  have hlim := tendsto_radial_tent_of_sublevel_profile n (F := F) (fun i => (hmono i).measurable)
    (fun i s hs => ⟨div_nonneg measureReal_nonneg (hv i).le, (div_le_one (hv i)).mpr (by
      calc
        _ ≤ (ν i).real univ := measureReal_mono (subset_univ _)
        _ = v i := by simp [ν, v, measureReal_def])⟩)
    (fun s hs => by
      have H := tendsto_ball_volume_ratio_of_pinched_window M hn g hg hRic x ht htlim hL hδlim hpin
        hR (mul_pos hR hs.1)
      simpa only [mul_div_cancel_left₀ _ hR.ne'] using
        H.congr (fun i => (congrArg (fun z => z / v i) (hid i hs)).symm))
  apply hlim.congr
  intro i
  have H := integral_one_sub_sq_eq_weighted_sublevel (ν i) (hmeas i)
    ((ae_restrict_mem (μ := μ i) (hU i)).mono fun y => hrU i)
  change _ = (∫ y, 1 - (r i y) ^ 2 ∂ν i) / v i
  rw [H, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro a _
  dsimp [F]
  ring

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
