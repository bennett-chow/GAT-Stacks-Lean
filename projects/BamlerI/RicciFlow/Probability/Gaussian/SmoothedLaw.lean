/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.CDF
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual signed laws smoothed by independent Gaussian noise

The measure is the actual pushforward of `μ × gaussianReal 0 1` by
`(y,w) ↦ h y + ε*w`. Its integral CDF has a strictly positive density and is
C², strictly increasing onto `(0,1)`. Atoms and plateaus in the original signed
law are allowed. This is the distribution layer needed by the lower-exponent
Gaussian transfer for Bamler's Theorem 11.1; no geometric inequality is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- The SAME signed law obtained by adding independent standard Gaussian noise. -/
def gaussianSmoothedLaw (μ : Measure X) (h : X → ℝ) (ε : ℝ) : Measure ℝ :=
  Measure.map (fun p : X × ℝ => h p.1 + ε * p.2) (μ.prod (gaussianReal 0 1))

/-- The integral formula for the Gaussian-smoothed cumulative distribution. -/
def gaussianSmoothedCDF (μ : Measure X) (h : X → ℝ) (ε z : ℝ) : ℝ :=
  ∫ y, cdf (gaussianReal 0 1) ((z - h y) / ε) ∂μ

/-- The actual Gaussian mixture density, with its positive dilation factor. -/
def gaussianSmoothedDensity (μ : Measure X) (h : X → ℝ) (ε z : ℝ) : ℝ :=
  ∫ y, gaussianPDFReal 0 1 ((z - h y) / ε) / ε ∂μ

/-- The first density derivative obtained from the same Gaussian mixture. -/
def gaussianSmoothedDensityDerivative (μ : Measure X) (h : X → ℝ) (ε z : ℝ) : ℝ :=
  ∫ y, -((z - h y) / ε) * gaussianPDFReal 0 1 ((z - h y) / ε) / ε ^ 2 ∂μ

instance gaussianSmoothedLaw.instIsProbabilityMeasure (μ : Measure X)
    [IsProbabilityMeasure μ] (h : X → ℝ) (ε : ℝ) :
    IsProbabilityMeasure (gaussianSmoothedLaw μ h ε) := by
  unfold gaussianSmoothedLaw
  infer_instance

/-- Constant signed input gives exactly the translated, dilated Gaussian law. -/
theorem gaussianSmoothedLaw_const (μ : Measure X) [IsProbabilityMeasure μ] (c ε : ℝ) :
    gaussianSmoothedLaw μ (fun _ => c) ε = gaussianReal c ⟨ε ^ 2, sq_nonneg ε⟩ := by
  unfold gaussianSmoothedLaw
  change Measure.map ((fun w : ℝ => c + ε * w) ∘ Prod.snd)
    (μ.prod (gaussianReal 0 1)) = _
  rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  change Measure.map ((fun w : ℝ => c + w) ∘ (fun w : ℝ => ε * w))
    (gaussianReal 0 1) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]
  congr 1

/-- The integral formula retains the sign and translation of constant input. -/
theorem gaussianSmoothedCDF_const (μ : Measure X) [IsProbabilityMeasure μ] (c ε z : ℝ) :
    gaussianSmoothedCDF μ (fun _ => c) ε z = cdf (gaussianReal 0 1) ((z - c) / ε) := by
  simp [gaussianSmoothedCDF]

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} {ε : ℝ}

omit [CompactSpace X] [T2Space X] in
/-- The integral CDF is the ACTUAL CDF of the same signed product-pushforward law. -/
theorem cdf_gaussianSmoothedLaw (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    cdf (gaussianSmoothedLaw μ h ε) z = gaussianSmoothedCDF μ h ε z := by
  let f : X × ℝ → ℝ := fun p => h p.1 + ε * p.2
  have hm : Measurable f := (hh.measurable.comp measurable_fst).add
    (measurable_const.mul measurable_snd)
  have hs : MeasurableSet (f ⁻¹' Iic z) := measurableSet_Iic.preimage hm
  have hsection (y : X) : Prod.mk y ⁻¹' (f ⁻¹' Iic z) = Iic ((z - h y) / ε) := by
    ext w
    change h y + ε * w ≤ z ↔ w ≤ (z - h y) / ε
    rw [le_div_iff₀ hε]
    constructor <;> intro hw <;> nlinarith
  change cdf (Measure.map f (μ.prod (gaussianReal 0 1))) z = _
  rw [cdf_eq_real, Measure.real, Measure.map_apply hm measurableSet_Iic,
    Measure.prod_apply hs,
    ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Eventually.of_forall (fun _ => measure_lt_top _ _))]
  apply integral_congr_ae
  filter_upwards with y
  rw [hsection]
  exact (cdf_eq_real (gaussianReal 0 1) ((z - h y) / ε)).symm

omit [T2Space X] in
private theorem continuous_integral_on_compact {f : ℝ → X → ℝ}
    (hf : Continuous (fun p : ℝ × X => f p.1 p.2)) :
    Continuous (fun z => ∫ y, f z y ∂μ) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support isCompact_univ hf.continuousOn
    (fun _ _ _ hx => (hx (mem_univ _)).elim)

omit [T2Space X] in
/-- Continuity of the actual mixture density. -/
theorem continuous_gaussianSmoothedDensity (hh : Continuous h) :
    Continuous (gaussianSmoothedDensity μ h ε) := by
  apply continuous_integral_on_compact
  exact ((continuous_gaussianPDFReal 0 1).comp
    ((continuous_fst.sub (hh.comp continuous_snd)).div_const ε)).div_const ε

omit [T2Space X] in
/-- Continuity of the explicit first derivative of the actual mixture density. -/
theorem continuous_gaussianSmoothedDensityDerivative (hh : Continuous h) :
    Continuous (gaussianSmoothedDensityDerivative μ h ε) := by
  apply continuous_integral_on_compact
  have hq : Continuous (fun p : ℝ × X => (p.1 - h p.2) / ε) :=
    (continuous_fst.sub (hh.comp continuous_snd)).div_const ε
  exact (hq.neg.mul ((continuous_gaussianPDFReal 0 1).comp hq)).div_const (ε ^ 2)

/-- Differentiation of the actual CDF integral gives the actual mixture density. -/
theorem hasDerivAt_gaussianSmoothedCDF (hh : Continuous h) (z : ℝ) :
    HasDerivAt (gaussianSmoothedCDF μ h ε) (gaussianSmoothedDensity μ h ε z) z := by
  have hq : Continuous (fun p : ℝ × X => (p.1 - h p.2) / ε) :=
    (continuous_fst.sub (hh.comp continuous_snd)).div_const ε
  have hf := (continuous_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).comp hq
  have hd := ((continuous_gaussianPDFReal 0 1).comp hq).div_const ε
  have hder (p : ℝ) (_ : p ∈ (univ : Set ℝ)) (y : X) :
      HasDerivAt (fun q => cdf (gaussianReal 0 1) ((q - h y) / ε))
        (gaussianPDFReal 0 1 ((p - h y) / ε) / ε) p := by
    simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
      (hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) ((p - h y) / ε)).comp p
        (((hasDerivAt_id p).sub_const (h y)).div_const ε)
  exact DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    isOpen_univ isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    hf.continuousOn hd.continuousOn hder (mem_univ z)

/-- Differentiating the actual density gives its explicitly integrated derivative. -/
theorem hasDerivAt_gaussianSmoothedDensity (hh : Continuous h) (z : ℝ) :
    HasDerivAt (gaussianSmoothedDensity μ h ε)
      (gaussianSmoothedDensityDerivative μ h ε z) z := by
  have hq : Continuous (fun p : ℝ × X => (p.1 - h p.2) / ε) :=
    (continuous_fst.sub (hh.comp continuous_snd)).div_const ε
  have hf := ((continuous_gaussianPDFReal 0 1).comp hq).div_const ε
  have hd := (hq.neg.mul ((continuous_gaussianPDFReal 0 1).comp hq)).div_const (ε ^ 2)
  have hder (p : ℝ) (_ : p ∈ (univ : Set ℝ)) (y : X) :
      HasDerivAt (fun q => gaussianPDFReal 0 1 ((q - h y) / ε) / ε)
        (-((p - h y) / ε) * gaussianPDFReal 0 1 ((p - h y) / ε) / ε ^ 2) p := by
    have hh' := ((hasDerivAt_gaussianPDFReal 0 1 ((p - h y) / ε)).comp p
      (((hasDerivAt_id p).sub_const (h y)).div_const ε)).div_const ε
    convert hh' using 1 <;>
      simp only [Function.comp_def, id_eq, NNReal.coe_one, sub_zero]
    ring
  exact DifferentialGeometry.Analysis.hasDerivAt_integral_of_compact_support
    isOpen_univ isCompact_univ (fun _ _ _ hx => (hx (mem_univ _)).elim)
    hf.continuousOn hd.continuousOn hder (mem_univ z)

/-- The SAME actual law has the integrated mixture density on every half-open
interval, including reversed and zero-length intervals via `ENNReal.ofReal`. -/
theorem gaussianSmoothedLaw_Ioc (hh : Continuous h) (hε : 0 < ε) (a b : ℝ) :
    gaussianSmoothedLaw μ h ε (Ioc a b) =
      ENNReal.ofReal (∫ z in a..b, gaussianSmoothedDensity μ h ε z) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hasDerivAt_gaussianSmoothedCDF hh z)
    ((continuous_gaussianSmoothedDensity hh).intervalIntegrable a b)]
  rw [← measure_cdf (gaussianSmoothedLaw μ h ε), StieltjesFunction.measure_Ioc]
  rw [cdf_gaussianSmoothedLaw hh hε, cdf_gaussianSmoothedLaw hh hε]

/-- The actual mixture CDF is continuous. -/
theorem continuous_gaussianSmoothedCDF (hh : Continuous h) :
    Continuous (gaussianSmoothedCDF μ h ε) :=
  continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_gaussianSmoothedCDF hh z).continuousAt)

/-- The actual signed-law CDF has sufficient C² regularity for inverse-CDF calculus. -/
theorem contDiff_two_gaussianSmoothedCDF (hh : Continuous h) :
    ContDiff ℝ 2 (gaussianSmoothedCDF μ h ε) := by
  have hF : deriv (gaussianSmoothedCDF μ h ε) = gaussianSmoothedDensity μ h ε :=
    funext (fun z => (hasDerivAt_gaussianSmoothedCDF hh z).deriv)
  have hr : deriv (gaussianSmoothedDensity μ h ε) = gaussianSmoothedDensityDerivative μ h ε :=
    funext (fun z => (hasDerivAt_gaussianSmoothedDensity hh z).deriv)
  have hc : ContDiff ℝ 1 (gaussianSmoothedDensity μ h ε) :=
    contDiff_one_iff_deriv.mpr ⟨fun z => (hasDerivAt_gaussianSmoothedDensity hh z).differentiableAt,
      by rw [hr]; exact continuous_gaussianSmoothedDensityDerivative hh⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun z => (hasDerivAt_gaussianSmoothedCDF hh z).differentiableAt,
    by simp, by rwa [hF]⟩

omit [T2Space X] in
/-- Every actual noise-smoothed density is strictly positive, even for atomic input. -/
theorem gaussianSmoothedDensity_pos (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    0 < gaussianSmoothedDensity μ h ε z := by
  have hc : Continuous (fun y => gaussianPDFReal 0 1 ((z - h y) / ε) / ε) :=
    ((continuous_gaussianPDFReal 0 1).comp ((continuous_const.sub hh).div_const ε)).div_const ε
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hp (y : X) : 0 < gaussianPDFReal 0 1 ((z - h y) / ε) / ε :=
    div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) hε
  apply (integral_pos_iff_support_of_nonneg (fun y => (hp y).le) hi).mpr
  have hs : Function.support (fun y => gaussianPDFReal 0 1 ((z - h y) / ε) / ε) = univ := by
    ext y
    simp only [Function.mem_support, ne_eq, (hp y).ne', not_false_eq_true, mem_univ]
  simp only [hs, measure_univ, zero_lt_one]

/-- The actual signed mixture CDF is strictly increasing. -/
theorem strictMono_gaussianSmoothedCDF (hh : Continuous h) (hε : 0 < ε) :
    StrictMono (gaussianSmoothedCDF μ h ε) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_gaussianSmoothedCDF hh)
    (gaussianSmoothedDensity_pos hh hε)

/-- Finite inputs have probabilities strictly inside the unit interval. -/
theorem gaussianSmoothedCDF_mem_Ioo (hh : Continuous h) (hε : 0 < ε) (z : ℝ) :
    gaussianSmoothedCDF μ h ε z ∈ Ioo (0 : ℝ) 1 := by
  have hm := strictMono_gaussianSmoothedCDF (μ := μ) hh hε
  have hlo : 0 ≤ gaussianSmoothedCDF μ h ε (z - 1) := by
    rw [← cdf_gaussianSmoothedLaw hh hε]
    exact cdf_nonneg _ _
  have hhi : gaussianSmoothedCDF μ h ε (z + 1) ≤ 1 := by
    rw [← cdf_gaussianSmoothedLaw hh hε]
    exact cdf_le_one _ _
  exact ⟨hlo.trans_lt (hm (by linarith)), (hm (by linarith : z < z + 1)).trans_le hhi⟩

omit [CompactSpace X] [T2Space X] in
/-- The actual noise law has no missing mass at negative infinity. -/
theorem tendsto_gaussianSmoothedCDF_atBot (hh : Continuous h) (hε : 0 < ε) :
    Tendsto (gaussianSmoothedCDF μ h ε) atBot (𝓝 0) := by
  have he : (cdf (gaussianSmoothedLaw μ h ε) : ℝ → ℝ) = gaussianSmoothedCDF μ h ε :=
    funext (cdf_gaussianSmoothedLaw hh hε)
  rw [← he]
  exact tendsto_cdf_atBot _

omit [CompactSpace X] [T2Space X] in
/-- The actual noise law has total mass one at positive infinity. -/
theorem tendsto_gaussianSmoothedCDF_atTop (hh : Continuous h) (hε : 0 < ε) :
    Tendsto (gaussianSmoothedCDF μ h ε) atTop (𝓝 1) := by
  have he : (cdf (gaussianSmoothedLaw μ h ε) : ℝ → ℝ) = gaussianSmoothedCDF μ h ε :=
    funext (cdf_gaussianSmoothedLaw hh hε)
  rw [← he]
  exact tendsto_cdf_atTop _

/-- The actual signed mixture CDF has exactly the open unit interval as range. -/
theorem range_gaussianSmoothedCDF (hh : Continuous h) (hε : 0 < ε) :
    Set.range (gaussianSmoothedCDF μ h ε) = Ioo (0 : ℝ) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    exact gaussianSmoothedCDF_mem_Ioo hh hε z
  · intro a ha
    obtain ⟨x,hx⟩ := ((tendsto_gaussianSmoothedCDF_atBot (μ := μ) hh hε).eventually
      (gt_mem_nhds ha.1)).exists
    obtain ⟨y,hy⟩ := ((tendsto_gaussianSmoothedCDF_atTop (μ := μ) hh hε).eventually
      (lt_mem_nhds ha.2)).exists
    exact intermediate_value_univ x y (continuous_gaussianSmoothedCDF hh) ⟨hx.le,hy.le⟩

end ProbabilityTheory
