/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Order.EventualRatio
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianInitialMass
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianFloorAction

/-!
# Actual normalized Gaussian action from eventual budgets

The actual initial profile mass converges to one. Together with the exact
positive-floor action identity, this transfers independent eventual profile
and background bounds to the same constructed probability density.
The source limit precedes any limit in the positive floor or profile scales.
-/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace AnalyticMMP.TerminalMetric
/-- Eventual profile and background budgets pass through the actual fixed Gaussian normalization. -/
theorem eventually_gaussian_floor_action_le
    {J : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (i : J) → Ω i → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (hlaw : Tendsto (β := ProbabilityMeasure (ℝ × ℝ))
      (fun i => (⟨(μ i).map (Z i), inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ))) l
      (𝓝 (⟨volume.withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (gaussianPlaneDensity z)),
        isProbabilityMeasure_gaussianPlaneDensity⟩ : ProbabilityMeasure (ℝ × ℝ))))
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (han : ∀ x, 0 ≤ a x) (hbn : ∀ x, 0 ≤ b x)
    (ha1 : (∫ x, a x) = 1) (hb1 : (∫ x, b x) = 1)
    {f : (i : J) → Ω i → ℝ} (hf : ∀ i, Integrable (f i) (μ i))
    {ε L a₀ b₀ : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hA : ∀ δ > 0, ∀ᶠ i in l,
      (∫ s in (0 : ℝ)..L, ∫ x, gaussianPlaneProfile a b s (Z i x) * f i x ∂μ i) ≤ a₀ + δ)
    (hB : ∀ δ > 0, ∀ᶠ i in l, (∫ x, f i x ∂μ i) ≤ b₀ + δ) :
    let q := fun i => initiallyNormalizedFloorDensity (μ i)
      (fun s x => gaussianPlaneProfile a b s (Z i x)) ε
    ∀ δ > 0, ∀ᶠ i in l,
      (∫ s in (0 : ℝ)..L, ∫ x, q i s x * f i x ∂μ i) ≤
        (a₀ + ε * L * b₀) / (1 + ε) + δ := by
  let A := fun i => ∫ s in (0 : ℝ)..L,
    ∫ x, gaussianPlaneProfile a b s (Z i x) * f i x ∂μ i
  let B := fun i => ∫ x, f i x ∂μ i
  let D := fun i => (∫ x, gaussianPlaneProfile a b 0 (Z i x) ∂μ i) + ε
  let k := ε * L
  have hk : 0 ≤ k := mul_nonneg hε.le hL
  have hkp : 0 < 1 + k := add_pos_of_pos_of_nonneg zero_lt_one hk
  have hnum : ∀ δ > 0, ∀ᶠ i in l, A i + k * B i ≤ (a₀ + k * b₀) + δ := by
    intro δ hδ
    have hδp : 0 < δ / (1 + k) := div_pos hδ hkp
    filter_upwards [hA (δ / (1 + k)) hδp, hB (δ / (1 + k)) hδp] with i hAi hBi
    have hBmul := mul_le_mul_of_nonneg_left hBi hk
    have hid := div_mul_cancel₀ δ (ne_of_gt hkp)
    change A i ≤ a₀ + δ / (1 + k) at hAi
    change k * B i ≤ k * (b₀ + δ / (1 + k)) at hBmul
    nlinarith only [hAi, hBmul, hid]
  have hD : Tendsto D l (𝓝 (1 + ε)) :=
    (tendsto_gaussian_profile_mass_one hZ hlaw ha hb hca hcb han hbn ha1 hb1 0).add_const ε
  have ht := Filter.eventually_div_le_of_eventual_upper_bound
    (add_nonneg ha₀ (mul_nonneg hk hb₀)) (add_pos zero_lt_one hε) hD hnum
  dsimp only
  intro δ hδ
  filter_upwards [ht δ hδ] with i hi
  have hid := (gaussian_floor_probability_and_action (hZ i) ha hb hca hcb han hbn
    (hf i) hε hL).2.2.2
  rw [hid]
  exact hi
end AnalyticMMP.TerminalMetric

