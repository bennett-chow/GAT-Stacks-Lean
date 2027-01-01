/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBetaDini
import HarmonicMaps.QuantitativeStratification.AnnularBeta
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Actual stationary active-radius Dini integration

The geometric comparison and actual active-series theorem give finiteness
before conversion to real integrals, both in radius and in center. The
original stopping cutoff is retained. Graph and top scales remain separate.
Source: Chow--Jiang--Naber, v49 Chapter8, `e:annular:beta_control1`
and the preceding geometric-radius comparison.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Active continuous-radius Dini integration for the actual stationary-map
Jones function. This uses precisely the hypotheses of the active-series
estimate and its factor-four scale comparison. Almost-everywhere finiteness
is proved before the ordinary integral is formed. The local graph and the
top scales remain separate. -/
theorem IsDomainStationary.integral_lintegral_jonesBetaSq_above_cutoff_le
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k ≤ d) {ε η δ : ℝ} (hε : 0 < ε)
    (hη : η ≤ ε / (8 * (5 : ℝ) ^ d)) (hδ : 0 ≤ δ)
    (μ : Measure E) [IsFiniteMeasure μ] {T : Set E}
    (hT : ∀ᵐ y ∂μ, y ∈ T) {c L : E → ℝ} (hc : LipschitzWith 2 c)
    (hball : ∀ y ∈ ball (0 : E) (3 / 2), ball y 2 ⊆ Ω)
    (hcutoff : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 ≤ c y)
    (hzero : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), c y = 0 →
      Tendsto (regularizedDirichletEnergy hu y) (𝓝[>] 0) (𝓝 (L y)))
    (hpos : ∀ y ∈ T ∩ ball (0 : E) (3 / 2), 0 < c y →
      L y = regularizedDirichletEnergy hu y (c y))
    (hpinch : ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      regularizedDirichletEnergy hu y 2 - L y ≤ δ)
    (hsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      IsQuantitativelySymmetric hu k η x (10 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (hnonsym : ∀ j : ℕ, ∀ x ∈ T ∩ ball (0 : E) 1,
      c x < (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j →
      ¬ IsQuantitativelySymmetric hu (k + 1) ε x (2 * ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)))
    (B : ℝ≥0)
    (hmass : ∀ j : ℕ, ∀ y ∈ T ∩ ball (0 : E) (3 / 2),
      μ (ball y ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ≤
        (B : ℝ≥0∞) * (ENNReal.ofReal ((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j)) ^ k) :
    let F : E → ℝ≥0∞ := fun x =>
      ∫⁻ s in Ioc (c x) (1 / 8 : ℝ), μ.jonesBetaSq k x s
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
    (∀ᵐ x ∂μ.restrict (ball (0 : E) 1), F x < ∞) ∧
      (∀ᵐ x ∂μ.restrict (ball (0 : E) 1),
        IntegrableOn (fun s => (μ.jonesBetaSq k x s).toReal) (Ioc (c x) (1 / 8 : ℝ))
          (volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)) ∧
        (∫ s in Ioc (c x) (1 / 8 : ℝ), (μ.jonesBetaSq k x s).toReal
          ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) = (F x).toReal) ∧
      IntegrableOn (fun x => (F x).toReal) (ball (0 : E) 1) μ ∧
      (∫ x in ball (0 : E) 1, (F x).toReal ∂μ) ≤
        (Real.log 4 * (4 : ℝ) ^ (k + 2)) *
          (l2ApproximationConstant d ε * B * ((4 : ℝ) ^ d * δ) *
            (μ (ball (0 : E) (3 / 2))).toReal) := by
  classical
  let A : Set E := ball (0 : E) 1
  let F : E → ℝ≥0∞ := fun x =>
    ∫⁻ s in Ioc (c x) (1 / 8 : ℝ), μ.jonesBetaSq k x s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.log 4 * (4 : ℝ) ^ (k + 2))
  let K : ℝ≥0∞ := C * (ENNReal.ofReal (l2ApproximationConstant d ε) * B *
    ENNReal.ofReal ((4 : ℝ) ^ d * δ) * μ (ball (0 : E) (3 / 2)))
  have hc₀ : ∀ᵐ x ∂μ.restrict A, 0 ≤ c x := by
    filter_upwards [ae_restrict_of_ae hT, ae_restrict_mem measurableSet_ball] with x hxT hxA
    exact hcutoff x ⟨hxT, (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3 / 2)) hxA⟩
  have hF : Measurable F :=
    μ.measurable_lintegral_jonesBetaSq_above_cutoff k hc.continuous.measurable (1 / 8)
  have hlog : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hgeo := μ.lintegral_lintegral_jonesBetaSq_above_cutoff_le_geometric_sum
    k A hc.continuous.measurable hc₀
    (R := 1 / 8) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hgeo
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul hlog] at hgeo
  have hseries := h.tsum_lintegral_jonesBetaSq_active_le hd hΩ hΩb hk hε hη hδ μ hT hc
    hball hcutoff hzero hpos hpinch hsym hnonsym B hmass
  have hbound : (∫⁻ x in A, F x ∂μ) ≤ K :=
    hgeo.trans (mul_le_mul_right hseries C)
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
        ENNReal.ofReal_ne_top) (measure_ne_top μ _))
  have hfinite : (∫⁻ x in A, F x ∂μ) ≠ ∞ := ne_top_of_le_ne_top hK hbound
  have hfae : ∀ᵐ x ∂μ.restrict A, F x < ∞ := ae_lt_top hF hfinite
  refine ⟨hfae, ?_, integrable_toReal_of_lintegral_ne_top hF.aemeasurable hfinite, ?_⟩
  · filter_upwards [hfae] with x hx
    have hrad : Measurable (fun s : ℝ => μ.jonesBetaSq k x s) :=
      μ.measurable_jonesBetaSq_radius k x
    have hradfinite : (∫⁻ s in Ioc (c x) (1 / 8 : ℝ), μ.jonesBetaSq k x s
        ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≠ ∞ := hx.ne
    refine ⟨integrable_toReal_of_lintegral_ne_top hrad.aemeasurable hradfinite, ?_⟩
    exact integral_toReal hrad.aemeasurable (ae_lt_top hrad hradfinite)
  · rw [integral_toReal hF.aemeasurable hfae]
    have hh := ENNReal.toReal_mono hK hbound
    simpa only [K, C, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal
        (mul_nonneg hlog (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (k + 2))),
      ENNReal.toReal_ofReal (l2ApproximationConstant_pos hd hε).le,
      ENNReal.toReal_ofReal (show 0 ≤ (4 : ℝ) ^ d * δ from
        mul_nonneg (pow_nonneg (by norm_num) d) hδ)] using hh

end DeGiorgi
