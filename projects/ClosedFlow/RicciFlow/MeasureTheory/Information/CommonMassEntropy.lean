/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.RealDensity
import RicciFlow.MeasureTheory.WeightedMean
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Common mass and reference-entropy continuity

The own-density logarithms are square integrable under their own probability
measures. Their variances and the actual overlap mass control the difference
of reference entropies, even over an infinite reference measure.
For nonnegative densities, Real.log at zero is exactly the stated zero extension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Real

private theorem mul_log_div_nonneg {r e : ℝ} (he : 0 ≤ e) (her : e ≤ r) :
    0 ≤ e * log (r / e) := by
  rcases he.eq_or_lt with h | he
  · simp [← h]
  exact mul_nonneg he.le (log_nonneg ((one_le_div he).2 her))

private theorem mul_log_div_le_sub {r e : ℝ} (he : 0 ≤ e) (her : e ≤ r) :
    e * log (r / e) ≤ r - e := by
  rcases he.eq_or_lt with h | he
  · simp only [← h, zero_mul, sub_zero]
    simpa [← h] using her
  have hr : 0 < r := he.trans_le her
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr he)) he.le
  calc
    e * log (r / e) ≤ e * (r / e - 1) := h
    _ = r - e := by field_simp

private theorem mul_log_div_add_mul_log_le {r e m : ℝ} (hm : 0 < m)
    (he : 0 ≤ e) (her : e ≤ r) :
    e * log (r / e) + e * log m ≤ m * r - e := by
  rcases he.eq_or_lt with h | he
  · simp only [← h, zero_mul, zero_add, sub_zero]
    exact mul_nonneg hm.le (by simpa [← h] using her)
  have hr : 0 < r := he.trans_le her
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (mul_pos hm (div_pos hr he))) he.le
  rw [log_mul hm.ne' (div_pos hr he).ne'] at h
  calc
    e * log (r / e) + e * log m = e * (log m + log (r / e)) := by ring
    _ ≤ e * (m * (r / e) - 1) := h
    _ = m * r - e := by field_simp

private theorem mul_log_div_sub_mul_log_div {r s e : ℝ} (he : 0 ≤ e)
    (her : e ≤ r) (hes : e ≤ s) :
    e * log (r / e) - e * log (s / e) = e * log r - e * log s := by
  rcases he.eq_or_lt with h | he
  · simp [← h]
  rw [log_div (he.trans_le her).ne' he.ne', log_div (he.trans_le hes).ne' he.ne']
  ring

end Real



namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {ρ η σ : α → ℝ}

private theorem integrable_subdensity_log_ratio (hρm : Measurable ρ) (hηm : Measurable η)
    (hρ : Integrable ρ Λ) (hη0 : ∀ x, 0 ≤ η x) (hηρ : ∀ x, η x ≤ ρ x) :
    Integrable (fun x => η x * Real.log (ρ x / η x)) Λ := by
  have hη : Integrable η Λ := hρ.mono_nonneg hηm.aestronglyMeasurable
    (Eventually.of_forall hη0) (Eventually.of_forall hηρ)
  apply (hρ.sub hη).mono_nonneg (by fun_prop)
    (Eventually.of_forall (fun x => Real.mul_log_div_nonneg (hη0 x) (hηρ x)))
  exact Eventually.of_forall (fun x => Real.mul_log_div_le_sub (hη0 x) (hηρ x))

private theorem integral_subdensity_log_ratio_bounds (hρm : Measurable ρ) (hηm : Measurable η)
    (hρ : Integrable ρ Λ) (hρmass : (∫ x, ρ x ∂Λ) = 1)
    (hη0 : ∀ x, 0 ≤ η x) (hηρ : ∀ x, η x ≤ ρ x) (hm : 0 < ∫ x, η x ∂Λ) :
    0 ≤ (∫ x, η x * Real.log (ρ x / η x) ∂Λ) ∧
      (∫ x, η x * Real.log (ρ x / η x) ∂Λ) ≤
        -(∫ x, η x ∂Λ) * Real.log (∫ x, η x ∂Λ) := by
  refine ⟨integral_nonneg (fun x => Real.mul_log_div_nonneg (hη0 x) (hηρ x)), ?_⟩
  have hη : Integrable η Λ := hρ.mono_nonneg hηm.aestronglyMeasurable
    (Eventually.of_forall hη0) (Eventually.of_forall hηρ)
  have hgap := integrable_subdensity_log_ratio hρm hηm hρ hη0 hηρ
  have h := integral_mono (hgap.add (hη.mul_const (Real.log (∫ x, η x ∂Λ))))
    ((hρ.const_mul (∫ x, η x ∂Λ)).sub hη)
    (fun x => Real.mul_log_div_add_mul_log_le hm (hη0 x) (hηρ x))
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_add hgap (hη.mul_const _), integral_mul_const,
    integral_sub (hρ.const_mul _) hη, integral_const_mul, hρmass, mul_one] at h
  linarith

private theorem abs_common_density_log_means_sub_le (hρm : Measurable ρ) (hσm : Measurable σ)
    (hηm : Measurable η) (hρ : Integrable ρ Λ) (hσ : Integrable σ Λ)
    (hρmass : (∫ x, ρ x ∂Λ) = 1) (hσmass : (∫ x, σ x ∂Λ) = 1)
    (hη0 : ∀ x, 0 ≤ η x) (hηρ : ∀ x, η x ≤ ρ x) (hησ : ∀ x, η x ≤ σ x)
    (hR : Integrable (fun x => η x * Real.log (ρ x)) Λ)
    (hS : Integrable (fun x => η x * Real.log (σ x)) Λ)
    (hm : 0 < ∫ x, η x ∂Λ) :
    |(∫ x, η x * Real.log (ρ x) ∂Λ) / (∫ x, η x ∂Λ) -
      (∫ x, η x * Real.log (σ x) ∂Λ) / (∫ x, η x ∂Λ)| ≤
        -Real.log (∫ x, η x ∂Λ) := by
  have hA := integral_subdensity_log_ratio_bounds hρm hηm hρ hρmass hη0 hηρ hm
  have hB := integral_subdensity_log_ratio_bounds hσm hηm hσ hσmass hη0 hησ hm
  have hAi := integrable_subdensity_log_ratio hρm hηm hρ hη0 hηρ
  have hBi := integrable_subdensity_log_ratio hσm hηm hσ hη0 hησ
  have heq : (∫ x, η x * Real.log (ρ x / η x) ∂Λ) -
      (∫ x, η x * Real.log (σ x / η x) ∂Λ) =
        (∫ x, η x * Real.log (ρ x) ∂Λ) - (∫ x, η x * Real.log (σ x) ∂Λ) := by
    rw [← integral_sub hAi hBi, ← integral_sub hR hS]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => Real.mul_log_div_sub_mul_log_div
      (hη0 x) (hηρ x) (hησ x))
  rw [← sub_div, abs_div, abs_of_pos hm]
  apply (div_le_iff₀ hm).2
  rw [← heq]
  apply abs_le.mpr
  constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

end MeasureTheory

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {ρ η f : α → ℝ}

theorem abs_integral_subdensity_div_sub_integral_le_sqrt_variance
    (hρm : Measurable ρ) (hηm : Measurable η) (hη0 : ∀ x, 0 ≤ η x)
    (hηρ : ∀ x, η x ≤ ρ x)
    [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))]
    (hf : MemLp f 2 (Λ.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (hm : 0 < ∫ x, η x ∂Λ) :
    |(∫ x, η x * f x ∂Λ) / (∫ x, η x ∂Λ) -
      (∫ x, f x ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))| ≤
      Real.sqrt ((1 - ∫ x, η x ∂Λ) / (∫ x, η x ∂Λ) *
        variance f (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))) := by
  have hρ0 (x : α) : 0 ≤ ρ x := (hη0 x).trans (hηρ x)
  have hw0 (x : α) : 0 ≤ η x / ρ x := div_nonneg (hη0 x) (hρ0 x)
  have hw1 (x : α) : η x / ρ x ≤ 1 := by
    by_cases hr : ρ x = 0
    · simp [hr]
    · exact (div_le_one (lt_of_le_of_ne (hρ0 x) (Ne.symm hr))).2 (hηρ x)
  have he := integral_subdensity_div (Λ := Λ) hρm.aemeasurable (Eventually.of_forall hρ0)
    (Eventually.of_forall hη0) (Eventually.of_forall hηρ)
  have h := abs_integral_mul_div_sub_integral_le_sqrt_variance (w := fun x => η x / ρ x) hf
    (hηm.div hρm).aestronglyMeasurable (Eventually.of_forall hw0)
    (Eventually.of_forall hw1) (by rwa [he])
  rw [he, integral_mul_subdensity_div hρm.aemeasurable (Eventually.of_forall hρ0)
    (Eventually.of_forall hη0) (Eventually.of_forall hηρ)] at h
  exact h

end ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {ρ σ η : α → ℝ}

theorem abs_log_density_integral_sub_le_of_common_subdensity
    (hρm : Measurable ρ) (hσm : Measurable σ) (hηm : Measurable η)
    (hη0 : ∀ x, 0 ≤ η x) (hηρ : ∀ x, η x ≤ ρ x) (hησ : ∀ x, η x ≤ σ x)
    [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))]
    [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (σ x)))]
    (hR : MemLp (fun x => Real.log (ρ x)) 2
      (Λ.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (hS : MemLp (fun x => Real.log (σ x)) 2
      (Λ.withDensity (fun x => ENNReal.ofReal (σ x))))
    (hm : 0 < ∫ x, η x ∂Λ) :
    |(∫ x, Real.log (ρ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) -
      (∫ x, Real.log (σ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (σ x)))| ≤
      (Real.sqrt (variance (fun x => Real.log (ρ x))
        (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))) +
       Real.sqrt (variance (fun x => Real.log (σ x))
        (Λ.withDensity (fun x => ENNReal.ofReal (σ x))))) *
          Real.sqrt ((1 - ∫ x, η x ∂Λ) / (∫ x, η x ∂Λ)) -
            Real.log (∫ x, η x ∂Λ) := by
  have hρ0 (x : α) : 0 ≤ ρ x := (hη0 x).trans (hηρ x)
  have hσ0 (x : α) : 0 ≤ σ x := (hη0 x).trans (hησ x)
  have hρ := integrable_density_of_isFiniteMeasure (Λ := Λ)
    hρm.aemeasurable (Eventually.of_forall hρ0)
  have hσ := integrable_density_of_isFiniteMeasure (Λ := Λ)
    hσm.aemeasurable (Eventually.of_forall hσ0)
  have hρmass := integral_density_eq_one (Λ := Λ) hρm.aemeasurable (Eventually.of_forall hρ0)
  have hσmass := integral_density_eq_one (Λ := Λ) hσm.aemeasurable (Eventually.of_forall hσ0)
  have hη : Integrable η Λ := hρ.mono_nonneg hηm.aestronglyMeasurable
    (Eventually.of_forall hη0) (Eventually.of_forall hηρ)
  have hm1 : (∫ x, η x ∂Λ) ≤ 1 :=
    (integral_mono hη hρ hηρ).trans_eq hρmass
  have hRω : Integrable (fun x => η x * Real.log (ρ x)) Λ :=
    (integrable_withDensity_ofReal_iff hηm.aemeasurable (Eventually.of_forall hη0)).1
      ((hR.integrable (by norm_num)).mono_measure
        (withDensity_mono (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal (hηρ x)))))
  have hSω : Integrable (fun x => η x * Real.log (σ x)) Λ :=
    (integrable_withDensity_ofReal_iff hηm.aemeasurable (Eventually.of_forall hη0)).1
      ((hS.integrable (by norm_num)).mono_measure
        (withDensity_mono (Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal (hησ x)))))
  have hmid := abs_common_density_log_means_sub_le hρm hσm hηm hρ hσ
    hρmass hσmass hη0 hηρ hησ hRω hSω hm
  have hleft := abs_integral_subdensity_div_sub_integral_le_sqrt_variance
    hρm hηm hη0 hηρ hR hm
  have hright := abs_integral_subdensity_div_sub_integral_le_sqrt_variance
    hσm hηm hη0 hησ hS hm
  rw [Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hm1) hm.le)] at hleft hright
  have htri := abs_sub_le
    (∫ x, Real.log (ρ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))
    ((∫ x, η x * Real.log (ρ x) ∂Λ) / (∫ x, η x ∂Λ))
    (∫ x, Real.log (σ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (σ x)))
  have htri' := abs_sub_le
    ((∫ x, η x * Real.log (ρ x) ∂Λ) / (∫ x, η x ∂Λ))
    ((∫ x, η x * Real.log (σ x) ∂Λ) / (∫ x, η x ∂Λ))
    (∫ x, Real.log (σ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (σ x)))
  rw [abs_sub_comm ((∫ x, η x * Real.log (ρ x) ∂Λ) / (∫ x, η x ∂Λ))] at hleft
  nlinarith

end MeasureTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {ρ σ : α → ℝ}

theorem integral_min_eq_one_sub_half_integral_abs_sub
    (hρ : Integrable ρ Λ) (hσ : Integrable σ Λ)
    (hρmass : (∫ x, ρ x ∂Λ) = 1) (hσmass : (∫ x, σ x ∂Λ) = 1) :
    (∫ x, min (ρ x) (σ x) ∂Λ) = 1 - (1 / 2 : ℝ) * ∫ x, |ρ x - σ x| ∂Λ := by
  have heq : (fun x => min (ρ x) (σ x)) =
      (fun x => (ρ x + σ x - |ρ x - σ x|) / 2) := by
    funext x
    rcases le_total (ρ x) (σ x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hsum : Integrable (fun x => ρ x + σ x) Λ := hρ.add hσ
  have habs : Integrable (fun x => |ρ x - σ x|) Λ := (hρ.sub hσ).abs
  rw [heq, integral_div, integral_sub hsum habs,
    integral_add hρ hσ, hρmass, hσmass]
  ring

theorem abs_log_density_integral_sub_le
    (hρm : Measurable ρ) (hσm : Measurable σ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hσ0 : ∀ x, 0 ≤ σ x)
    [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))]
    [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (σ x)))]
    (hR : MemLp (fun x => Real.log (ρ x)) 2
      (Λ.withDensity (fun x => ENNReal.ofReal (ρ x))))
    (hS : MemLp (fun x => Real.log (σ x)) 2
      (Λ.withDensity (fun x => ENNReal.ofReal (σ x))))
    (hδ : (1 / 2 : ℝ) * (∫ x, |ρ x - σ x| ∂Λ) < 1) :
    |(∫ x, Real.log (ρ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) -
      (∫ x, Real.log (σ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (σ x)))| ≤
      (Real.sqrt (variance (fun x => Real.log (ρ x))
        (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))) +
       Real.sqrt (variance (fun x => Real.log (σ x))
        (Λ.withDensity (fun x => ENNReal.ofReal (σ x))))) *
          Real.sqrt (((1 / 2 : ℝ) * ∫ x, |ρ x - σ x| ∂Λ) /
            (1 - (1 / 2 : ℝ) * ∫ x, |ρ x - σ x| ∂Λ)) -
              Real.log (1 - (1 / 2 : ℝ) * ∫ x, |ρ x - σ x| ∂Λ) := by
  have hρ := integrable_density_of_isFiniteMeasure (Λ := Λ)
    hρm.aemeasurable (Eventually.of_forall hρ0)
  have hσ := integrable_density_of_isFiniteMeasure (Λ := Λ)
    hσm.aemeasurable (Eventually.of_forall hσ0)
  have hρmass := integral_density_eq_one (Λ := Λ) hρm.aemeasurable (Eventually.of_forall hρ0)
  have hσmass := integral_density_eq_one (Λ := Λ) hσm.aemeasurable (Eventually.of_forall hσ0)
  have hm := integral_min_eq_one_sub_half_integral_abs_sub hρ hσ hρmass hσmass
  have h := abs_log_density_integral_sub_le_of_common_subdensity hρm hσm
    (hρm.min hσm) (fun x => le_min (hρ0 x) (hσ0 x))
    (fun x => min_le_left (ρ x) (σ x)) (fun x => min_le_right (ρ x) (σ x))
    hR hS (by rw [hm]; linarith)
  simpa only [hm, sub_sub_cancel] using h

end MeasureTheory

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α]

/-- Uniform bounds on own-logarithm variances transfer vanishing total variation to vanishing
reference-entropy gaps. The common reference may vary with the index, and no finite reference
mass or bound on absolute entropy means is assumed. -/
theorem tendsto_log_density_integral_sub_of_variance_bound {l : Filter ι}
    (Λ : ι → Measure α) {ρ σ : ι → α → ℝ}
    (hρm : ∀ i, Measurable (ρ i)) (hσm : ∀ i, Measurable (σ i))
    (hρ0 : ∀ i x, 0 ≤ ρ i x) (hσ0 : ∀ i x, 0 ≤ σ i x)
    [∀ i, IsProbabilityMeasure ((Λ i).withDensity (fun x => ENNReal.ofReal (ρ i x)))]
    [∀ i, IsProbabilityMeasure ((Λ i).withDensity (fun x => ENNReal.ofReal (σ i x)))]
    (hR : ∀ i, MemLp (fun x => Real.log (ρ i x)) 2
      ((Λ i).withDensity (fun x => ENNReal.ofReal (ρ i x))))
    (hS : ∀ i, MemLp (fun x => Real.log (σ i x)) 2
      ((Λ i).withDensity (fun x => ENNReal.ofReal (σ i x))))
    {C : ℝ}
    (hVR : ∀ i, variance (fun x => Real.log (ρ i x))
      ((Λ i).withDensity (fun x => ENNReal.ofReal (ρ i x))) ≤ C)
    (hVS : ∀ i, variance (fun x => Real.log (σ i x))
      ((Λ i).withDensity (fun x => ENNReal.ofReal (σ i x))) ≤ C)
    (hδ : Tendsto (fun i => (1 / 2 : ℝ) * ∫ x, |ρ i x - σ i x| ∂Λ i) l (𝓝 0)) :
    Tendsto (fun i =>
      (∫ x, Real.log (ρ i x) ∂(Λ i).withDensity (fun x => ENNReal.ofReal (ρ i x))) -
      (∫ x, Real.log (σ i x) ∂(Λ i).withDensity (fun x => ENNReal.ofReal (σ i x))))
        l (𝓝 0) := by
  let δ : ι → ℝ := fun i => (1 / 2 : ℝ) * ∫ x, |ρ i x - σ i x| ∂Λ i
  have hd : Tendsto δ l (𝓝 0) := hδ
  have hratio : Tendsto (fun i => δ i / (1 - δ i)) l (𝓝 0) := by
    simpa only [Pi.div_def, sub_zero, zero_div] using
      hd.div (tendsto_const_nhds.sub hd) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hlog : Tendsto (fun i => Real.log (1 - δ i)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hd).log (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hbound : Tendsto (fun i => 2 * Real.sqrt C * Real.sqrt (δ i / (1 - δ i)) -
      Real.log (1 - δ i)) l (𝓝 0) := by
    simpa using (hratio.sqrt.const_mul (2 * Real.sqrt C)).sub hlog
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hbound
  filter_upwards [(tendsto_order.1 hd).2 1 zero_lt_one] with i hi
  have h := abs_log_density_integral_sub_le (hρm i) (hσm i) (hρ0 i) (hσ0 i)
    (hR i) (hS i) hi
  apply h.trans
  have hsum : Real.sqrt (variance (fun x => Real.log (ρ i x))
      ((Λ i).withDensity (fun x => ENNReal.ofReal (ρ i x)))) +
      Real.sqrt (variance (fun x => Real.log (σ i x))
      ((Λ i).withDensity (fun x => ENNReal.ofReal (σ i x)))) ≤ 2 * Real.sqrt C := by
    linarith [Real.sqrt_le_sqrt (hVR i), Real.sqrt_le_sqrt (hVS i)]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)) _

end MeasureTheory
