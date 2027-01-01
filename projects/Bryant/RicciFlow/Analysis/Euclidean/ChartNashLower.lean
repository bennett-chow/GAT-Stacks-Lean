/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.CutoffHeatPotential
import RicciFlow.MeasureTheory.Information.CutoffPotentialMean
import RicciFlow.MeasureTheory.Integral.RealDensity

/-! # A lower energy-entropy estimate from one nearly Euclidean probability chart -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology ContDiff
namespace RicciFlow.Analysis.Euclidean
private abbrev E := EuclideanSpace ℝ (Fin 4)
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- Heat density in a compact Euclidean coordinate window, without the physical Jacobian. -/
def chartHeatMeasure (f : E → ℝ) (K : Set E) : Measure E :=
  (volume.restrict K).withDensity (fun x => ENNReal.ofReal ((unitHeatAmplitude f x) ^ 2))

private theorem chart_heat_integral (f : E → ℝ) (hf : ContDiff ℝ 2 f) (K : Set E)
    (h : E → ℝ) :
    (∫ x, h x ∂chartHeatMeasure f K) = ∫ x in K, (unitHeatAmplitude f x)^2 * h x := by
  have hc : Continuous (unitHeatAmplitude f) := by
    change Continuous (fun x => (4 * π)⁻¹ * exp (-f x / 2))
    fun_prop (disch := exact hf.continuous)
  exact integral_withDensity_ofReal (hc.pow 2).aemeasurable (ae_of_all _ fun x => sq_nonneg _)

/-- The ambient physical probability appears only through its true potential mean,
variance and score. The domination constant is the inverse volume distortion of
the Euclidean chart. The score distortion is the comparison of inverse metrics. -/
theorem chart_perelman_mean_lower (f χ : E → ℝ) (hf : ContDiff ℝ 2 f) (hχ : ContDiff ℝ 2 χ)
    (K : Set E) (hK : IsCompact K) (hs : tsupport χ ⊆ K) (e : E → X) (he : Measurable e)
    (F S : X → ℝ) (hF : Measurable F) (hF₂ : MemLp F 2 ν) (hS : Measurable S)
    (hSi : Integrable S ν) (hS₀ : ∀ x, 0 ≤ S x) (hFf : ∀ x ∈ K, F (e x) = f x)
    {C A G δ : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hG₀ : 0 ≤ G) (hδ : 0 < δ)
    (hdom : (chartHeatMeasure f K).map e ≤ ENNReal.ofReal C • ν)
    (hχle : ∀ x ∈ K, (χ x) ^ 2 ≤ 1) (hcut : ∀ x ∈ K, ‖fderiv ℝ χ x‖ ^ 2 ≤ G)
    (hgrad : ∀ x ∈ K, ‖fderiv ℝ f x‖ ^ 2 ≤ A * S (e x)) :
    let m := ∫ x, (χ x)^2 ∂chartHeatMeasure f K
    0 ≤ (1 + δ) * A * C * (∫ x, S x ∂ν) + 4 * (1 + δ⁻¹) * G * C +
      m * ((∫ x, F x ∂ν) - 4) + sqrt (variance F ν * (m * (C - m))) +
      m * log m + (C - m) := by
  intro m
  let ρ := chartHeatMeasure f K
  let w := fun x => (unitHeatAmplitude f x)^2
  let q := fun x => (χ x)^2
  have hq : Continuous q := hχ.continuous.pow 2
  have hw : Continuous w := by
    change Continuous (fun x => ((4 * π)⁻¹ * exp (-f x / 2))^2)
    fun_prop (disch := exact hf.continuous)
  have hae : ∀ᵐ x ∂ρ, x ∈ K :=
    withDensity_absolutelyContinuous _ _ |>.ae_le (ae_restrict_mem hK.measurableSet)
  have hρK : ρ.real univ = ∫ x in K, w x := by
    simpa only [integral_const, smul_eq_mul, mul_one] using
      (chart_heat_integral f hf K (fun _ => 1))
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    change ((volume.restrict K).withDensity _ univ) < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => sq_nonneg _))).mp
      (hw.continuousOn.integrableOn_compact hK).hasFiniteIntegral
  let := hfin
  have hρmap : ((ρ.map e).real univ) = ρ.real univ := by simp [measureReal_def, he]
  have hρC : ρ.real univ ≤ C := by
    rw [← hρmap, measureReal_def]
    have hh := hdom univ
    simpa [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono (by simp) hh
  have hmass : m = ∫ x in K, q x * w x := by
    rw [show m = ∫ x, q x ∂ρ from rfl, chart_heat_integral f hf]
    simp only [mul_comm, w, q]
  let Q := ρ.withDensity (fun x => ENNReal.ofReal (q x))
  have hQle : Q ≤ ρ := by
    calc
      _ ≤ ρ.withDensity (fun _ => (1 : ℝ≥0∞)) := withDensity_mono <| hae.mono (fun x hx => by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hχle x hx))
      _ = ρ := withDensity_one
  let : IsFiniteMeasure Q := ⟨(hQle univ).trans_lt (measure_lt_top _ _)⟩
  have hQmap : (Q.map e).real univ = m := by
    have hm : (∫ x, (1 : ℝ) ∂Q) = m := by
      rw [integral_withDensity_ofReal hq.aemeasurable (ae_of_all _ fun x => sq_nonneg (χ x))]
      simp [m,q,ρ]
    simpa [measureReal_def, he] using hm
  have hmean := abs_dominated_measure_mean_error_le (d := 4) hC
    ((Measure.map_mono hQle he).trans hdom) hF₂
  dsimp only at hmean
  have hFm : Measurable (fun x => F x - 4) := hF.sub measurable_const
  rw [hQmap, integral_map he.aemeasurable hFm.aestronglyMeasurable]
    at hmean
  have hcmean : (∫ x, F (e x) - 4 ∂Q) = ∫ x in K, q x * w x * (f x - 4) := by
    rw [integral_withDensity_ofReal hq.aemeasurable (ae_of_all _ fun x => sq_nonneg (χ x)),
      chart_heat_integral f hf]
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    dsimp only [w]
    rw [hFf x hx]
    ring
  rw [hcmean] at hmean
  have hcmp := (le_abs_self _).trans hmean
  have hSc := hSi.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  have hScore : (∫ x, S (e x) ∂ρ) ≤ C * ∫ x, S x ∂ν := by
    have hh := integral_mono_measure hdom (ae_of_all _ hS₀) hSc
    rw [integral_map he.aemeasurable hS.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal hC, smul_eq_mul] at hh
    exact hh
  have hSp : Integrable (fun x => S (e x)) ρ :=
    (integrable_map_measure hS.aestronglyMeasurable he.aemeasurable).mp (hSc.mono_measure hdom)
  have hi (v : E → ℝ) (hv : Continuous v) : Integrable v ρ := by
    rw [show ρ = (volume.restrict K).withDensity (fun x => ENNReal.ofReal (w x)) from rfl,
      integrable_withDensity_ofReal_iff hw.aemeasurable (ae_of_all _ fun x => sq_nonneg _)]
    exact (hw.mul hv).continuousOn.integrableOn_compact hK
  have hd (v : E → ℝ) (hv : ContDiff ℝ 2 v) : Continuous (fun x => ‖fderiv ℝ v x‖^2) :=
    (hv.continuous_fderiv (by norm_num)).norm.pow 2
  have hE : (∫ x in K, q x * w x * ‖fderiv ℝ f x‖^2) ≤ A * (C * ∫ x, S x ∂ν) := by
    calc
      _ = ∫ x, q x * ‖fderiv ℝ f x‖^2 ∂ρ := by
        rw [chart_heat_integral f hf]
        exact setIntegral_congr_fun hK.measurableSet fun x _ => by dsimp [w]; ring
      _ ≤ ∫ x, A * S (e x) ∂ρ :=
        integral_mono_ae (hi _ (hq.mul (hd _ hf))) (hSp.const_mul A) <| hae.mono fun x hx =>
          (mul_le_of_le_one_left (sq_nonneg _) (hχle x hx)).trans (hgrad x hx)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hScore hA
  have hG : (∫ x in K, w x * ‖fderiv ℝ χ x‖^2) ≤ G * C := by
    rw [← chart_heat_integral f hf]
    have hh := integral_mono_ae (hi _ (hd _ hχ)) (integrable_const G)
      (hae.mono (fun x hx => hcut x hx))
    rw [integral_const,smul_eq_mul,mul_comm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hρC hG₀)
  have hmissing : (∫ x in K, (1 - q x) * w x) ≤ C - m := by
    have hm : (∫ x in K, (1 - q x) * w x) = ρ.real univ - m := by
      rw [hρK, hmass]
      change _ = (∫ x in K, w x) - ∫ x in K, (q * w) x
      rw [← integral_sub (hw.continuousOn.integrableOn_compact hK)
        ((hq.mul hw).continuousOn.integrableOn_compact hK)]
      exact setIntegral_congr_fun hK.measurableSet fun x _ => by dsimp; ring
    linarith only [hm, hρC]
  have H := localized_perelman_potential_four f χ hf hχ K hK hs hδ
  dsimp only at H
  change 0 ≤ (1+δ)*_ + 4*(1+δ⁻¹)*_ + _ + _ + _ at H
  rw [← hmass] at H
  have h₁ := mul_le_mul_of_nonneg_left hE (show 0 ≤ 1 + δ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hG (show 0 ≤ 4 * (1 + δ⁻¹) by positivity)
  linarith only [H, h₁, h₂, hcmp, hmissing]
end RicciFlow.Analysis.Euclidean
