/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.ModelVolumeComparison
import RicciFlow.Geometry.Comparison.VolumeRatioLowerBound

/-! Changing the comparison model has an explicit logarithmic error. -/

noncomputable section
open Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

/-- Actual positive finite ball volume cancels in the logarithmic comparison.
No equality of different model volumes or Ricci-bound hypothesis is used. -/
theorem smoothVolumeRatio_log_change_model
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ K₁ K₂ r : ℝ} (hδ : 0 ≤ δ)
    (hK₁lo : -(δ ^ 2) ≤ K₁) (hK₁ : K₁ ≤ 0)
    (hK₂lo : -(δ ^ 2) ≤ K₂) (hK₂ : K₂ ≤ 0) (x : M) (hr : 0 < r) :
    |Real.log (smoothVolumeRatio g K₁ x r).toReal -
      Real.log (smoothVolumeRatio g K₂ x r).toReal| ≤
        δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg x hr
  have hμ := ENNReal.toReal_pos hm.1 hm.2
  have hform (K : ℝ) (hK : K ≤ 0) :
      Real.log (smoothVolumeRatio g K x r).toReal =
        Real.log ((riemannianVolumeMeasure I M g) (riemannianBallOf g x r)).toReal -
          Real.log (modelVolume K (Module.finrank ℝ E) r) := by
    have hmodel := modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩
    rw [smoothVolumeRatio, ENNReal.toReal_div, ENNReal.toReal_ofReal hmodel.le,
      Real.log_div hμ.ne' hmodel.ne']
  rw [hform K₁ hK₁, hform K₂ hK₂]
  convert abs_log_modelVolume_sub_le hn hδ hK₂lo hK₂ hK₁lo hK₁ hr using 1
  congr 1
  ring

/-- Exponentiating the proved logarithmic comparison transfers a positive
ratio floor with its exact exponential loss. -/
theorem smoothVolumeRatio_div_exp_le_model
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ K₁ K₂ r : ℝ} (hδ : 0 ≤ δ)
    (hK₁lo : -(δ ^ 2) ≤ K₁) (hK₁ : K₁ ≤ 0)
    (hK₂lo : -(δ ^ 2) ≤ K₂) (hK₂ : K₂ ≤ 0) (x : M) (hr : 0 < r) :
    (smoothVolumeRatio g K₂ x r).toReal /
      Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r) ≤
        (smoothVolumeRatio g K₁ x r).toReal := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg x hr
  have hpos (K : ℝ) (hK : K ≤ 0) : 0 < (smoothVolumeRatio g K x r).toReal := by
    rw [smoothVolumeRatio, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (modelVolume_pos hn hr
        ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩).le]
    exact div_pos (ENNReal.toReal_pos hm.1 hm.2)
      (modelVolume_pos hn hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩)
  have hlo := (abs_le.mp (smoothVolumeRatio_log_change_model
    g hg hδ hK₁lo hK₁ hK₂lo hK₂ x hr)).1
  have he := Real.exp_le_exp.mpr
    (show Real.log (smoothVolumeRatio g K₂ x r).toReal -
        δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r ≤
      Real.log (smoothVolumeRatio g K₁ x r).toReal by linarith)
  simpa only [Real.exp_sub, Real.exp_log (hpos K₂ hK₂), Real.exp_log (hpos K₁ hK₁)] using he

variable [ConnectedSpace M]

/-- A uniform floor for any chosen model in the admissible curvature interval.
The outer radius remains explicit; taking it bounded makes the loss uniform. -/
theorem smoothVolumeRatio_chosen_model_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v K R : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v)
    (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p x : M) (hd : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹)
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 2 * δ⁻¹) :
    (v / modelVolume (-1) (Module.finrank ℝ E) 2) /
      Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) ≤
        (smoothVolumeRatio g K x r).toReal := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hm : 0 < modelVolume (-1) (Module.finrank ℝ E) 2 :=
    modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩
  have hbase := smoothVolumeRatio_lower_of_curvature_scale_noncollapse
    g hg hδ hRic p x hd hvol hr (hrR.trans hR)
  have he : Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r) ≤
      Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR (by positivity))
  calc
    _ ≤ (v / modelVolume (-1) (Module.finrank ℝ E) 2) /
        Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r) :=
      div_le_div_of_nonneg_left (div_nonneg hv hm.le) (Real.exp_pos _) he
    _ ≤ (smoothVolumeRatio g (-(δ ^ 2)) x r).toReal /
        Real.exp (δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r) :=
      div_le_div_of_nonneg_right hbase (Real.exp_pos _).le
    _ ≤ _ := smoothVolumeRatio_div_exp_le_model g hg hδ.le hKlo hK le_rfl
      (neg_nonpos.mpr (sq_nonneg δ)) x hr

/-- Below the curvature radius, the chosen-model ratio has a positive floor
depending only on dimension and the actual noncollapse constant. -/
theorem smoothVolumeRatio_chosen_model_uniform_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v K : ℝ} (hδ : 0 < δ) (hv : 0 ≤ v)
    (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p x : M) (hd : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹)
    (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ δ⁻¹) :
    (v / modelVolume (-1) (Module.finrank ℝ E) 2) /
      Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        (smoothVolumeRatio g K x r).toReal := by
  have hh := smoothVolumeRatio_chosen_model_lower g hg hδ hv hKlo hK hRic p x
    hd hvol hr hrR (by have hi := inv_pos.mpr hδ; linarith : δ⁻¹ ≤ 2 * δ⁻¹)
  have he : δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * δ⁻¹ =
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by field_simp
  simpa only [he] using hh

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
