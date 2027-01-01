/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Scaling
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Area
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticVolumeRatio

/-! Positive asymptotic volume ratio forces pinching on every fixed-width annulus at infinity. -/
noncomputable section
open Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure Geometry.Curvature Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
local notation "VR" => PDE.RicciFlow.Perelman.KappaSolutions.normalizedBallVolumeRatio
variable {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : NeZero (Module.finrank ℝ V₄) := ⟨by simp⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem avr_unit_volume_eq :
    PDE.RicciFlow.Perelman.KappaSolutions.euclideanUnitBallVolume 4 =
      ENNReal.ofReal (euclideanUnitBallVolume 4) :=
  euclidean_volume_unit_ball_eq_ofReal_model _ (by norm_num)

omit [T2Space (TangentBundle (𝓡 4) M)] [ConnectedSpace M] in
theorem normalizedBallVolumeRatio_toReal_four (g : SmoothRiemannianMetric (𝓡 4) M) (p : M)
    {s : ℝ} (hs : 0 < s) :
    (VR g p s).toReal = (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p s) /
      (euclideanUnitBallVolume 4 * s^4) := by
  rw [PDE.RicciFlow.Perelman.KappaSolutions.normalizedBallVolumeRatio,finrank_euclideanSpace_fin,
    avr_unit_volume_eq,ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (euclideanUnitBallVolume_pos 4).le,ENNReal.toReal_ofReal (pow_nonneg hs.le 4)]
  rfl

theorem tendsto_logVolumeRatio_at_infinity (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hRic : RicciBoundedBelow g 0)
    (hV : 0 < AVR g p) :
    Tendsto (logVolumeRatio g 0 p) atTop (𝓝 (-Real.log (AVR g p).toReal)) := by
  have ht := PDE.RicciFlow.Perelman.KappaSolutions.tendsto_normalizedBallVolumeRatio_atTop g hg
    hRic p
  have hf : AVR g p ≠ ⊤ := (PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio_le_one
    g hg hRic p).trans_lt ENNReal.one_lt_top |>.ne
  have hreal := (ENNReal.continuousAt_toReal hf).tendsto.comp ht
  have hlog := (Real.continuousAt_log (ENNReal.toReal_pos hV.ne' hf).ne').tendsto.comp hreal
  apply hlog.neg.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change -Real.log (VR g p s).toReal = logVolumeRatio g 0 p s
  rw [logVolumeRatio,neg_zero,finrank_euclideanSpace_fin,modelVolume_zero 4 _ (by norm_num),
    normalizedBallVolumeRatio_toReal_four g p hs]

/-- The lower normalized unit volume of each blowdown follows from the single asymptotic
volume growth hypothesis. The logarithmic volume drop vanishes along all positive scales
tending to infinity, without first extracting a sequence. -/
theorem blowdown_volume_data (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hRic : RicciBoundedBelow g 0) (hV : 0 < AVR g p) :
    (∀ (s : ℝ) (hs : 0 < s), let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      euclideanUnitBallVolume 4 * (AVR g p).toReal ≤
        (riemannianVolumeMeasure (𝓡 4) M G).real (riemannianBallOf G p 1)) ∧
      Tendsto (annularVolumeDrop g 0 p) atTop (𝓝 0) := by
  constructor
  · intro s hs
    have hb := PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio_le_ratio g p hs
    have hf : VR g p s ≠ ⊤ :=
      (PDE.RicciFlow.Perelman.KappaSolutions.normalizedBallVolumeRatio_le_one g hg hRic p hs)
        |>.trans_lt ENNReal.one_lt_top |>.ne
    have hr := ENNReal.toReal_mono hf hb
    rw [normalizedBallVolumeRatio_toReal_four g p hs] at hr
    have hω := euclideanUnitBallVolume_pos 4
    have h := (le_div_iff₀ (mul_pos hω (pow_pos hs 4))).mp hr
    dsimp only
    rw [volume_real_blowup_ball g p hs 1,mul_one,finrank_euclideanSpace_fin]
    rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (pow_pos hs 4)]
    linarith only [h]
  · have ht := tendsto_logVolumeRatio_at_infinity g hg p hRic hV
    have h₁ := ht.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
    have h₂ := ht.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))
    change Tendsto (fun s : ℝ => |logVolumeRatio g 0 p (4*s) - logVolumeRatio g 0 p (s/4)|)
      atTop (𝓝 0)
    simpa only [Function.comp_def,id_eq,sub_self,abs_zero]
      using (h₁.sub h₂).abs

end DifferentialGeometry.FourManifold
