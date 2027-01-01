import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating an integral of a series

Termwise differentiation of the integral of a series, given almost-everywhere summable bounds on
the terms and their derivatives.
-/
noncomputable section
open Set MeasureTheory
open scoped Topology

namespace IndexTheory

namespace Analysis

section IntegralSeriesDeriv

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*}
  [Countable ι]

omit [Countable ι] in
private theorem cc_integrable_summable {H : ι → α → ℝ} {b : ι → ℝ} (hb : Summable b)
    (hm : ∀ i, AEStronglyMeasurable (H i) μ) (hH : ∀ i, ∀ᵐ x ∂μ, |H i x| ≤ b i) :
    (∀ i, Integrable (H i) μ) ∧ Summable fun i => ∫ x, ‖H i x‖ ∂μ := by
  refine ⟨fun i => Integrable.of_bound (hm i) (b i) (hH i),
    Summable.of_norm_bounded (hb.mul_right (μ.real univ)) fun i => ?_⟩
  exact norm_integral_le_of_norm_le_const ((hH i).mono fun x hx => by
    rw [norm_norm]; exact hx)

/-- **Differentiating an integral of a series termwise.** On a finite measure space, let
`F_i(τ, ·)` and `G_i(τ, ·)` be measurable and a.e. bounded by a summable `b_i` for `τ` in an open
preconnected `J`, with `d/dτ ∫ F_i(τ) = ∫ G_i(τ)` on `J`. Then
`d/dτ ∫ Σ_i F_i(τ) = ∫ Σ_i G_i(t)` at every `t ∈ J`. -/
theorem hasDerivAt_integral_tsum {F G : ι → ℝ → α → ℝ} {b : ι → ℝ} (hb : Summable b)
    {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J) {t : ℝ} (ht : t ∈ J)
    (hmF : ∀ i τ, τ ∈ J → AEStronglyMeasurable (F i τ) μ)
    (hmG : ∀ i τ, τ ∈ J → AEStronglyMeasurable (G i τ) μ)
    (hF : ∀ i τ, τ ∈ J → ∀ᵐ x ∂μ, |F i τ x| ≤ b i)
    (hG : ∀ i τ, τ ∈ J → ∀ᵐ x ∂μ, |G i τ x| ≤ b i)
    (hd : ∀ i τ, τ ∈ J → HasDerivAt (fun σ => ∫ x, F i σ x ∂μ) (∫ x, G i τ x ∂μ) τ) :
    HasDerivAt (fun τ => ∫ x, ∑' i, F i τ x ∂μ) (∫ x, ∑' i, G i t x ∂μ) t := by
  have hFs : ∀ τ ∈ J, ∑' i, (∫ x, F i τ x ∂μ) = ∫ x, ∑' i, F i τ x ∂μ := fun τ hτ =>
    let h := cc_integrable_summable hb (fun i => hmF i τ hτ) (fun i => hF i τ hτ)
    integral_tsum_of_summable_integral_norm h.1 h.2
  have hGt := cc_integrable_summable hb (fun i => hmG i t ht) (fun i => hG i t ht)
  rw [← integral_tsum_of_summable_integral_norm hGt.1 hGt.2]
  have hbound : ∀ i τ, τ ∈ J → ‖∫ x, G i τ x ∂μ‖ ≤ b i * μ.real univ := fun i τ hτ =>
    norm_integral_le_of_norm_le_const (hG i τ hτ)
  have hsumF : Summable fun i => ∫ x, F i t x ∂μ :=
    Summable.of_norm_bounded (hb.mul_right (μ.real univ)) fun i =>
      norm_integral_le_of_norm_le_const (hF i t ht)
  have hD := hasDerivAt_tsum_of_isPreconnected (hb.mul_right (μ.real univ)) hJ hJc
    (g := fun i σ => ∫ x, F i σ x ∂μ) (g' := fun i σ => ∫ x, G i σ x ∂μ)
    (fun i τ hτ => hd i τ hτ) hbound ht hsumF ht
  refine hD.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  exact (hFs τ hτ).symm

end IntegralSeriesDeriv

end Analysis

end IndexTheory
