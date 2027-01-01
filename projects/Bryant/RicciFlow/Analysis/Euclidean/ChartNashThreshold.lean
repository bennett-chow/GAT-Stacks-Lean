/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.ChartNashLower

/-! # Sharp Nash tolerance for a high-mass almost-Euclidean physical chart -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology ContDiff
namespace RicciFlow.Analysis.Euclidean
private abbrev E := EuclideanSpace ℝ (Fin 4)

private theorem exists_nash_tolerance {ε V : ℝ} (hε : 0 < ε) (hV : 0 ≤ V) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ m v S F : ℝ, 1 - η ≤ m → m ≤ 1 + η →
      v ≤ V → S ≤ 2 + η →
      0 ≤ (1+η) * (1+η) * (1+η) * S + 4 * (1+η⁻¹) * η^2 * (1+η) +
        m * (F-4) + sqrt (v * (m * (1+η-m))) + m * log m + (1+η-m) →
      2 - ε ≤ F := by
  let P (r : ℝ) := (1+r)^3 * (2+r) + 4*(r^2+r)*(1+r) -
    (1-r)*(2+ε) + sqrt (V * ((1+r)*(2*r))) + (1+r)*r + 2*r
  have hc : Continuous P := by dsimp [P]; fun_prop
  have hn : P 0 < 0 := by simpa [P] using (neg_neg_of_pos hε)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r < 0 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const hn)
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨η,⟨hη, hη1⟩, hneg⟩ := (hr.and hev).exists
  refine ⟨η, ⟨hη,hη1⟩, ?_⟩
  intro m v S F hm hmc hv hS hLS
  by_contra! hbad
  have hm₀ : 0 < m := by linarith
  have hC : 0 < 1+η := by positivity
  have hdiff : 0 ≤ 1+η-m := by linarith
  have hsmall : 1+η-m ≤ 2*η := by linarith
  have hvb : v * (m*(1+η-m)) ≤ V * ((1+η)*(2*η)) := by
    apply (mul_le_mul_of_nonneg_right hv (mul_nonneg hm₀.le hdiff)).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul hmc hsmall hdiff hC.le) hV
  have hlog : m * log m ≤ (1+η)*η :=
    (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hm₀).trans (by linarith)) hm₀.le).trans
      (mul_le_mul_of_nonneg_right hmc hη.le)
  have hmean : m*(F-4) ≤ -(1-η)*(2+ε) := by
    have h₁ := mul_le_mul_of_nonneg_left (show F-4 ≤ -(2+ε) by linarith) hm₀.le
    have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2+ε by positivity)
    linarith
  have hs := mul_le_mul_of_nonneg_left hS (show 0 ≤ (1+η)*(1+η)*(1+η) by positivity)
  have heq : (1+η⁻¹)*η^2 = η^2+η := by field_simp
  dsimp only [P] at hneg
  have hcut : 4*(1+η⁻¹)*η^2*(1+η) = 4*(η^2+η)*(1+η) := by
    rw [← heq]; ring
  rw [hcut] at hLS
  linarith only [hLS,hs,hmean, Real.sqrt_le_sqrt hvb,hlog,hsmall,hneg]

/-- The tolerance is independent of the probability space, the cutoff center, and
the physical heat row. The hypotheses compare a particular chart with the ambient
probability at unit parabolic scale, including its captured Euclidean mass. -/
theorem exists_chart_nash_tolerance {ε V : ℝ} (hε : 0 < ε) (hV : 0 ≤ V) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ {X : Type*} [MeasurableSpace X] {ν : Measure X}
      [IsProbabilityMeasure ν] (f χ : E → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 χ →
      ∀ K : Set E, IsCompact K → tsupport χ ⊆ K → ∀ (e : E → X), Measurable e →
      ∀ F S : X → ℝ, Measurable F → MemLp F 2 ν → Measurable S → Integrable S ν →
      (∀ x, 0 ≤ S x) → (∀ x ∈ K, F (e x) = f x) → variance F ν ≤ V →
      (∫ x, S x ∂ν) ≤ 2 + η →
      (chartHeatMeasure f K).map e ≤ ENNReal.ofReal (1 + η) • ν →
      (∀ x ∈ K, (χ x) ^ 2 ≤ 1) → (∀ x ∈ K, ‖fderiv ℝ χ x‖ ^ 2 ≤ η ^ 2) →
      (∀ x ∈ K, ‖fderiv ℝ f x‖ ^ 2 ≤ (1 + η) * S (e x)) →
      (∫ x, (χ x) ^ 2 ∂chartHeatMeasure f K) ∈ Icc (1 - η) (1 + η) →
      -ε ≤ (∫ x, F x ∂ν) - 2 := by
  obtain ⟨η,hη,H⟩ := exists_nash_tolerance hε hV
  refine ⟨η,hη,?_⟩
  intro X _ ν _ f χ hf hχ K hK hs e he F S hF hF₂ hS hSi hS₀ hFf hv hscore hdom hχle hcut hgrad hm
  have h := chart_perelman_mean_lower f χ hf hχ K hK hs e he F S hF hF₂ hS hSi hS₀ hFf
    (by linarith [hη.1] : 0 ≤ 1+η) (by linarith [hη.1] : 0 ≤ 1+η) (sq_nonneg η) hη.1
    hdom hχle hcut hgrad
  linarith only [H _ _ _ _ hm.1 hm.2 hv hscore h]
end RicciFlow.Analysis.Euclidean
