import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OriginalProfile
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialMoment
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentIntegral

/-! # The centered distance-squared tent has vanishing Laplacian comparison defect -/
noncomputable section
open Set Manifold MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- All radial tent averages in balls of radius at most four converge to one third. -/
theorem tendsto_radial_tent_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4) :
    let μ := fun i => riemannianVolumeMeasure (𝓡 4) (M i) (g i)
    let U := fun i => riemannianBallOf (g i) (p i) R
    Tendsto (fun i => (∫ y in U i, 1 - ((riemannianEDistOf (g i) (p i) y).toReal / R)^2 ∂μ i) /
      (μ i).real (U i)) atTop (𝓝 (1 / 3)) := by
  intro μ U
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let ν i := (μ i).restrict (U i)
  let v i := (μ i).real (U i)
  let ρ i (y : M i) := (riemannianEDistOf (g i) (p i) y).toReal / R
  have hm i : Measurable (ρ i) :=
    ((continuous_riemannianEDist (g i) (p i)).measurable.ennreal_toReal).div_const _
  have hu i : MeasurableSet (U i) :=
    (isOpen_lt (continuous_riemannianEDist (g i) (p i)) continuous_const).measurableSet
  have hf (i : ℕ) : IsFiniteMeasure (ν i) := by
    let : IsFiniteMeasureOnCompacts (μ i) := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    apply isFiniteMeasure_restrict.mpr
    exact ((measure_mono (μ := μ i) (s := U i) (t := riemannianClosedBallOf (g i) (p i) R)
      (fun y hy => (show riemannianEDistOf (g i) (p i) y < ENNReal.ofReal R from hy).le)).trans_lt
      ((hg i).closedEBall_isCompact _ _).measure_lt_top).ne
  let (i : ℕ) : IsFiniteMeasure (ν i) := hf i
  have hv i : 0 < v i := riemannianBall_volume_real_pos (g i) (hg i) (p i) hR
  let F i (s : ℝ) := (ν i).real {y | ρ i y < s} / v i
  have hmono i : Monotone (F i) := fun x z hxz => div_le_div_of_nonneg_right
    (measureReal_mono (fun _ hy => hy.trans_le hxz)) (hv i).le
  have hlim := tendsto_radial_tent_of_sublevel_profile 4 (F := F) (fun i => (hmono i).measurable)
    (fun i s _ => ⟨div_nonneg measureReal_nonneg (hv i).le, (div_le_one (hv i)).mpr (by
      calc
        _ ≤ (ν i).real univ := measureReal_mono (subset_univ _)
        _ = v i := by simp [ν, v, measureReal_def])⟩) (fun s hs => by
      have hset (i : ℕ) : {y | ρ i y < s} = riemannianBallOf (g i) (p i) (R*s) := by
        ext y
        change (riemannianEDistOf (g i) (p i) y).toReal/R < s ↔
          riemannianEDistOf (g i) (p i) y < ENNReal.ofReal (R*s)
        rw [div_lt_iff₀ hR, ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _),
          mul_comm s R]
      have hRs := mul_le_of_le_one_right hR.le hs.2
      have H := tendsto_ball_volume_ratio_of_fixed_window M g hg p hδ hδ₀ hRic hpin hR hR₄
        (mul_pos hR hs.1) (hRs.trans hR₄)
      simp only [mul_div_cancel_left₀ _ hR.ne'] at H
      apply H.congr
      intro i
      change _ = ((μ i).restrict (U i) {y | ρ i y < s}).toReal / v i
      rw [Measure.restrict_apply (measurableSet_lt (hm i) measurable_const),hset,
        inter_eq_left.mpr (riemannianBallOf_mono (g i) (p i) hRs)]
      rfl)
  norm_num at hlim
  apply hlim.congr
  intro i
  have H := integral_one_sub_sq_eq_weighted_sublevel (ν i) (hm i)
    ((ae_restrict_mem (μ := μ i) (hu i)).mono fun y hy =>
      (show ρ i y ∈ Icc (0:ℝ) 1 from ⟨div_nonneg ENNReal.toReal_nonneg hR.le,
        (div_le_one hR).mpr (ENNReal.toReal_lt_of_lt_ofReal hy).le⟩))
  change _ = (∫ y, 1 - (ρ i y)^2 ∂ν i) / v i
  rw [H, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp [F]
  ring

end DifferentialGeometry.FourManifold
