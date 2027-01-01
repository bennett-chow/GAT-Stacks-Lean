/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonCoordinates
import RicciFlow.Geometry.Operator.JetRegularity
import Mathlib.Probability.ConditionalProbability

/-! The Poisson-coordinate full-energy inequality for genuine normalized
averages. Measurability is derived from local smoothness, not assumed. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M]

/-- The full sharp coordinate energy on a measurable working set is bounded
by the two normalized Poisson energies with the exact separation factor.
For positive finite volume, the conditioned measure is the genuine average. -/
theorem average_sharpEnergy_poissonDifferenceCoordinate_le (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {h₀ h₁ : M → ℝ} {U S : Set M} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (μ : Measure M) {d : ℝ} (hd : 0 < d) :
    (∫⁻ y, ENNReal.ofReal (sharpScalarEnergy g n δ
      (poissonDifferenceCoordinate h₀ h₁ d) y) ∂μ[|S]) ≤
      ENNReal.ofReal ((2 * d ^ 2)⁻¹) *
        ((∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g n δ h₁ y) ∂μ[|S]) +
         (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g n δ h₀ y) ∂μ[|S])) := by
  have hc : ContinuousOn (fun y => ENNReal.ofReal (sharpPoissonEnergy g n δ h₁ y)) S :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_correctedHessianEnergy g 2 (((n : ℝ) - 1) * δ ^ 2) hU h₁s).mono hSU)
  have hm : AEMeasurable (fun y => ENNReal.ofReal (sharpPoissonEnergy g n δ h₁ y)) μ[|S] :=
    (hc.aemeasurable hS).mono_ac Measure.smul_absolutelyContinuous
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal ((2 * d ^ 2)⁻¹) *
        (ENNReal.ofReal (sharpPoissonEnergy g n δ h₁ y) +
         ENNReal.ofReal (sharpPoissonEnergy g n δ h₀ y)) ∂μ[|S] := by
      apply lintegral_mono_ae
      apply ProbabilityTheory.ae_cond_of_forall_mem hS
      intro y hy
      have he := ENNReal.ofReal_le_ofReal
        (sharpEnergy_poissonDifferenceCoordinate_le g hn δ hRic hU h₀s h₁s hd (hSU hy))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
        (sharpPoissonEnergy_nonneg g hn δ hRic h₁ y)
        (sharpPoissonEnergy_nonneg g hn δ hRic h₀ y)] at he
      exact he
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hm]

/-- Quantitative input budgets transfer linearly to the harmonic coordinate.
No finite-integral or measurability assumption is hidden in this estimate. -/
theorem average_sharpEnergy_poissonDifferenceCoordinate_le_budget
    (g : SmoothRiemannianMetric I M) {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {h₀ h₁ : M → ℝ} {U S : Set M} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ U) (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ U)
    (μ : Measure M) {d : ℝ} (hd : 0 < d) {e₀ e₁ : ℝ≥0∞}
    (he₀ : (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g n δ h₀ y) ∂μ[|S]) ≤ e₀)
    (he₁ : (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g n δ h₁ y) ∂μ[|S]) ≤ e₁) :
    (∫⁻ y, ENNReal.ofReal (sharpScalarEnergy g n δ
      (poissonDifferenceCoordinate h₀ h₁ d) y) ∂μ[|S]) ≤
      ENNReal.ofReal ((2 * d ^ 2)⁻¹) * (e₁ + e₀) :=
  (average_sharpEnergy_poissonDifferenceCoordinate_le g hn δ hRic hU hS hSU h₀s h₁s μ hd)
    |>.trans (mul_le_mul' le_rfl (add_le_add he₁ he₀))

end CheegerJiangNaber
