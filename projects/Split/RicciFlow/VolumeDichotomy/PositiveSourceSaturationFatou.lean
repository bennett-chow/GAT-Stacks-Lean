/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationLimit
import RicciFlow.VolumeDichotomy.DirichletComparison
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Fatou for the genuine initial and source terms simultaneously -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

private theorem positiveSourceSaturation_sum_lintegral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {F : X → ℝ≥0∞} {G : Y → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z, Sum.elim F G z ∂(μ.map Sum.inl + ν.map Sum.inr)) =
      (∫⁻ x, F x ∂μ) + ∫⁻ y, G y ∂ν := by
  rw [lintegral_add_measure, lintegral_map (hF.sumElim hG) measurable_inl,
    lintegral_map (hF.sumElim hG) measurable_inr]
  rfl

/-- Fatou preserves the sum of the two nonnegative terms. The error may
vanish without monotonicity of either the cutoff or the saturation. -/
theorem positiveSourceSaturation_two_term_fatou
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {F : ℕ → X → ℝ≥0∞} {G : ℕ → Y → ℝ≥0∞}
    {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hf : Measurable f) (hg : Measurable g)
    (hFlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGlim : ∀ y, Tendsto (fun n => G n y) atTop (𝓝 (g y)))
    {C : ℝ≥0∞} {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ n, (∫⁻ x, F n x ∂μ) + (∫⁻ y, G n y ∂ν) ≤ C + e n) :
    (∫⁻ x, f x ∂μ) + (∫⁻ y, g y ∂ν) ≤ C := by
  let σ := μ.map Sum.inl + ν.map Sum.inr
  let H := fun n => Sum.elim (F n) (G n)
  let h := Sum.elim f g
  have hH (n : ℕ) : Measurable (H n) := (hF n).sumElim (hG n)
  have hlim (z : X ⊕ Y) : Tendsto (fun n => H n z) atTop (𝓝 (h z)) := by
    cases z with
    | inl x => exact hFlim x
    | inr y => exact hGlim y
  have hi := lintegral_liminf_le (μ := σ) (u := atTop) hH
  have hid : (fun z => liminf (fun n => H n z) atTop) = h :=
    funext fun z => (hlim z).liminf_eq
  rw [hid] at hi
  have hbound' (n : ℕ) : (∫⁻ z, H n z ∂σ) ≤ C + e n := by
    rw [positiveSourceSaturation_sum_lintegral μ ν (hF n) (hG n)]
    exact hbound n
  have hC : Tendsto (fun n => C+e n) atTop (𝓝 C) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hfinal : (∫⁻ z, h z ∂σ) ≤ C :=
    hi.trans ((liminf_le_liminf (Eventually.of_forall hbound')).trans_eq hC.liminf_eq)
  rwa [positiveSourceSaturation_sum_lintegral μ ν hf hg] at hfinal

/-- Kernel version of simultaneous two-term Fatou. It retains the literal
iterated time/source integral with the original chosen kernel. -/
theorem positiveSourceSaturation_kernel_two_term_fatou
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel ℝ X) [IsSFiniteKernel κ]
    (τ : Measure ℝ) [SFinite τ]
    {F : ℕ → X → ℝ≥0∞} {G : ℕ → ℝ → X → ℝ≥0∞}
    {f : X → ℝ≥0∞} {g : ℝ → X → ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (Function.uncurry (G n)))
    (hf : Measurable f) (hg : Measurable (Function.uncurry g))
    (hFlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hGlim : ∀ t x, Tendsto (fun n => G n t x) atTop (𝓝 (g t x)))
    {C : ℝ≥0∞} {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0))
    (hbound : ∀ n, (∫⁻ x, F n x ∂μ) + (∫⁻ t, ∫⁻ x, G n t x ∂κ t ∂τ) ≤ C + e n) :
    (∫⁻ x, f x ∂μ) + (∫⁻ t, ∫⁻ x, g t x ∂κ t ∂τ) ≤ C := by
  have hb (n : ℕ) : (∫⁻ x, F n x ∂μ) +
      (∫⁻ z, Function.uncurry (G n) z ∂(τ ⊗ₘ κ)) ≤ C+e n := by
    rw [Measure.lintegral_compProd (hG n)]
    exact hbound n
  have hh := positiveSourceSaturation_two_term_fatou μ (τ ⊗ₘ κ) hF hG hf hg hFlim
    (fun z => hGlim z.1 z.2) he hb
  rwa [Measure.lintegral_compProd hg] at hh

end RicciFlow.VolumeDichotomy
