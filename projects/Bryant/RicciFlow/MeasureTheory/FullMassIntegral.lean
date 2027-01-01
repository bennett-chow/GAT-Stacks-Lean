/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Integral bounds on sets of arbitrarily large probability -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory.Measure
variable {X : Type*} [MeasurableSpace X]

/-- Uniform integral bounds on sets with summably small omitted mass imply a global
bound. No nesting or measurability of the chosen sets or of the integrand is required. -/
theorem lintegral_le_of_summable_omissions (μ : Measure X) (f : X → ℝ≥0∞)
    {U : ℕ → Set X} {a : ℝ≥0∞} (hsum : (∑' n, μ (U n)ᶜ) ≠ ⊤)
    (hb : ∀ n, ∫⁻ x in U n, f x ∂μ ≤ a) : ∫⁻ x, f x ∂μ ≤ a := by
  let D := fun N : ℕ => ⋂ n ≥ N, U n
  have hmono : Monotone D := fun _ _ h _ hx => mem_iInter₂.mpr fun n hn =>
    mem_iInter₂.mp hx n (h.trans hn)
  have hfull : ∀ᵐ x ∂μ, x ∈ ⋃ N, D N := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp hx
    exact mem_iUnion.mpr ⟨N,mem_iInter₂.mpr fun n hn => not_not.mp (hN n hn)⟩
  calc
    ∫⁻ x, f x ∂μ = ∫⁻ x in ⋃ N, D N, f x ∂μ := by rw [restrict_eq_self_of_ae_mem hfull]
    _ = ⨆ N, ∫⁻ x in D N, f x ∂μ := setLIntegral_iUnion_of_directed f hmono.directed_le
    _ ≤ a := iSup_le fun N => (lintegral_mono_set (fun _ hx => mem_iInter₂.mp hx N le_rfl)).trans
      (hb N)

/-- On a probability space it suffices to capture every real threshold below one. -/
theorem lintegral_le_of_large_mass_sets (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ≥0∞) {a : ℝ≥0∞}
    (h : ∀ q : ℝ≥0, q < 1 → ∃ U : Set X, MeasurableSet U ∧ (q : ℝ) < μ.real U ∧
      ∫⁻ x in U, f x ∂μ ≤ a) : ∫⁻ x, f x ∂μ ≤ a := by
  let r : ℕ → ℝ≥0 := fun n => (1/2 : ℝ≥0)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hr₁ (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose U hU hq hb using fun n => h (1-r n) (tsub_lt_self zero_lt_one (hr n))
  apply μ.lintegral_le_of_summable_omissions f (U := U) _ hb
  apply ne_top_of_le_ne_top (tsum_geometric_lt_top.mpr (by norm_num : (1/2 : ℝ≥0∞) < 1)).ne
  apply ENNReal.tsum_le_tsum
  intro n
  have hl := hq n
  rw [NNReal.coe_sub (hr₁ n),NNReal.coe_one] at hl
  have hc : μ.real (U n)ᶜ ≤ (r n : ℝ) := by
    rw [probReal_compl_eq_one_sub (hU n)]
    linarith
  have hc' := ENNReal.ofReal_le_ofReal hc
  have he : ((1/2 : ℝ≥0) : ℝ≥0∞) = 1/2 := by norm_num
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal,
    r,ENNReal.coe_pow,he] using hc'

end MeasureTheory.Measure
