/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfile
import RicciFlow.MeasureTheory.Measure.NormalizedTiltedDensity

/-!
# Actual shifted Gaussian profiles and exponential tilts

The shifted multiplier times the exponential tilt equals the transport
profile times an explicit constant. We prove its actual tilt integral,
its integrability domain, the normalized measure identity, and its unit
mass limit from the log partition and original profile mass limits.
These identities do not supply the KRF row or source-law hypotheses.
-/

noncomputable section
open MeasureTheory
namespace AnalyticMMP.TerminalMetric
/-- Exponential tilting converts the shifted multiplier into the original plane profile. -/
theorem gaussianPlaneProfile_shift_mul_exp (a b : ℝ → ℝ) (s x y : ℝ) :
    gaussianPlaneProfile a b 0 (x - s, y) * Real.exp (s * x / 2) =
      Real.exp (s ^ 2 / 4) * gaussianPlaneProfile a b s (x, y) := by
  unfold gaussianPlaneProfile
  simp only [sub_zero]
  have he : ((x - s) ^ 2 + y ^ 2) / 4 + s * x / 2 =
      s ^ 2 / 4 + (x ^ 2 + y ^ 2) / 4 := by ring
  calc
    _ = 4 * Real.pi * a (x - s) * b y *
        Real.exp (((x - s) ^ 2 + y ^ 2) / 4 + s * x / 2) := by
      rw [Real.exp_add]; ring
    _ = _ := by rw [he, Real.exp_add]; ring
end AnalyticMMP.TerminalMetric

namespace AnalyticMMP.TerminalMetric
/-- Exact mass of the shifted profile under the actual exponential tilt. -/
theorem integral_shift_gaussianPlaneProfile_tilted
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ × ℝ) (a b : ℝ → ℝ) (s : ℝ) :
    (∫ x, gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2)
      ∂μ.tilted (fun x => s * (Z x).1 / 2)) =
      Real.exp (s ^ 2 / 4) / (∫ x, Real.exp (s * (Z x).1 / 2) ∂μ) *
        ∫ x, gaussianPlaneProfile a b s (Z x) ∂μ := by
  rw [integral_tilted]
  have he (x : Ω) :
      (Real.exp (s * (Z x).1 / 2) / (∫ x, Real.exp (s * (Z x).1 / 2) ∂μ)) •
          gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2) =
        (Real.exp (s ^ 2 / 4) / (∫ x, Real.exp (s * (Z x).1 / 2) ∂μ)) *
          gaussianPlaneProfile a b s (Z x) := by
    simp only [smul_eq_mul]
    have h := gaussianPlaneProfile_shift_mul_exp a b s (Z x).1 (Z x).2
    change gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2) *
      Real.exp (s * (Z x).1 / 2) =
      Real.exp (s ^ 2 / 4) * gaussianPlaneProfile a b s (Z x) at h
    calc
      _ = (gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2) *
        Real.exp (s * (Z x).1 / 2)) /
          (∫ x, Real.exp (s * (Z x).1 / 2) ∂μ) := by ring
      _ = _ := by rw [h]; ring
  simp_rw [he]
  exact integral_const_mul _ _

/-- Integrability of the original profile gives the actual shifted-profile tilt domain. -/
theorem integrable_shift_gaussianPlaneProfile_tilted
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Ω → ℝ × ℝ) (a b : ℝ → ℝ) (s : ℝ)
    (he : Integrable (fun x => Real.exp (s * (Z x).1 / 2)) μ)
    (hw : Integrable (fun x => gaussianPlaneProfile a b s (Z x)) μ) :
    Integrable (fun x => gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2))
      (μ.tilted (fun x => s * (Z x).1 / 2)) := by
  rw [integrable_tilted_iff he]
  convert hw.const_mul (Real.exp (s ^ 2 / 4)) using 1
  funext x
  simp only [smul_eq_mul]
  rw [mul_comm]
  exact gaussianPlaneProfile_shift_mul_exp a b s (Z x).1 (Z x).2
end AnalyticMMP.TerminalMetric

namespace AnalyticMMP.TerminalMetric
/-- The actual normalized shifted tilt is the original normalized Gaussian profile measure. -/
theorem withDensity_normalized_shift_gaussianPlaneProfile_tilted
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NeZero μ]
    {Z : Ω → ℝ × ℝ} (hZ : Measurable Z)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (s : ℝ)
    (he : Integrable (fun x => Real.exp (s * (Z x).1 / 2)) μ) :
    (μ.tilted (fun x => s * (Z x).1 / 2)).withDensity
      (fun x => ENNReal.ofReal
        (gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2) /
          (∫ y, gaussianPlaneProfile a b 0 ((Z y).1 - s, (Z y).2)
            ∂μ.tilted (fun y => s * (Z y).1 / 2)))) =
      μ.withDensity (fun x => ENNReal.ofReal
        (gaussianPlaneProfile a b s (Z x) / (∫ y, gaussianPlaneProfile a b s (Z y) ∂μ))) := by
  have hF : AEMeasurable
      (fun x => gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2)) μ := by
    apply Measurable.aemeasurable
    unfold gaussianPlaneProfile
    fun_prop
  rw [withDensity_normalized_tilted_eq he hF]
  have hid (x : Ω) : Real.exp (s * (Z x).1 / 2) *
      gaussianPlaneProfile a b 0 ((Z x).1 - s, (Z x).2) =
        Real.exp (s ^ 2 / 4) * gaussianPlaneProfile a b s (Z x) := by
    rw [mul_comm]
    exact gaussianPlaneProfile_shift_mul_exp a b s (Z x).1 (Z x).2
  simp_rw [hid]
  rw [integral_const_mul]
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    congr 1
    exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- Actual tilted shifted-profile masses tend to one from log partition and profile mass limits. -/
theorem tendsto_integral_shift_gaussianPlaneProfile_tilted
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, NeZero (μ i)] (Z : ∀ i, Ω i → ℝ × ℝ)
    (a b : ℝ → ℝ) (s : ℝ)
    (he : ∀ i, Integrable (fun x => Real.exp (s * (Z i x).1 / 2)) (μ i))
    (hQ : Filter.Tendsto
      (fun i => Real.log (∫ x, Real.exp (s * (Z i x).1 / 2) ∂μ i)) l
      (nhds (s ^ 2 / 4)))
    (hw : Filter.Tendsto (fun i => ∫ x, gaussianPlaneProfile a b s (Z i x) ∂μ i)
      l (nhds 1)) :
    Filter.Tendsto
      (fun i => ∫ x, gaussianPlaneProfile a b 0 ((Z i x).1 - s, (Z i x).2)
        ∂(μ i).tilted (fun x => s * (Z i x).1 / 2)) l (nhds 1) := by
  have hmass : Filter.Tendsto (fun i => ∫ x, Real.exp (s * (Z i x).1 / 2) ∂μ i)
      l (nhds (Real.exp (s ^ 2 / 4))) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hQ
    simpa only [Function.comp_def, Real.exp_log (integral_exp_pos (he _))] using h
  have hratio := (tendsto_const_nhds (x := Real.exp (s ^ 2 / 4))).div
    hmass (Real.exp_ne_zero (s ^ 2 / 4))
  have hprod := hratio.mul hw
  simpa only [integral_shift_gaussianPlaneProfile_tilted, Pi.mul_apply, Pi.div_def,
    div_self (Real.exp_ne_zero (s ^ 2 / 4)), mul_one] using hprod
end AnalyticMMP.TerminalMetric
