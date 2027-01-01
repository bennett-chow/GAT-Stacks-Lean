/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import RicciFlow.MeasureTheory.Integral.WeightedComparisonConstant

/-! # Recovering reference measure on a bounded potential sublevel

The canonical Perelman weighted measure controls the reference measure on an
actual upper potential sublevel. The coefficient retains the Gaussian prefactor
and the actual upper level, giving the Z+2 factor needed in Bamler III,
arXiv:2009.03243v2, `eq_nab_eta1` and `eq_nab_eta2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {X : Type*} [MeasurableSpace X]

/-- On a measurable set where the actual potential is bounded above, the
reference measure is dominated by the canonical weighted measure with the
explicit reciprocal Gaussian-density coefficient. -/
theorem restrict_le_perelmanWeightedMeasure_of_potential_le
    (μ : Measure X) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) {f : X → ℝ} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) {B : ℝ} (hB : ∀ x ∈ s, f x ≤ B) :
    μ.restrict s ≤ ENNReal.ofReal (Real.exp B / perelmanDensityPrefactor n τ) •
      (perelmanWeightedMeasure μ n τ f).restrict s := by
  let ρ := fun x => ENNReal.ofReal (perelmanDensity n τ f x)
  let ν := perelmanWeightedMeasure μ n τ f
  have hp : 0 < perelmanDensityPrefactor n τ := prefactor_pos n hτ
  have hpos (x : X) : 0 < perelmanDensity n τ f x := mul_pos hp (Real.exp_pos _)
  have hm : Measurable ρ := (measurable_const.mul hf.neg.exp).ennreal_ofReal
  have he : (ν.restrict s).withDensity (fun x => (ρ x)⁻¹) = μ.restrict s := by
    rw [← restrict_withDensity hs]
    change ((μ.withDensity ρ).withDensity (fun x => (ρ x)⁻¹)).restrict s = _
    rw [withDensity_inv_same hm
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne')
      (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)]
  calc
    μ.restrict s = (ν.restrict s).withDensity (fun x => (ρ x)⁻¹) := he.symm
    _ ≤ (ν.restrict s).withDensity
        (fun _ => ENNReal.ofReal (Real.exp B / perelmanDensityPrefactor n τ)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hs] with x hx
      change (ENNReal.ofReal (perelmanDensity n τ f x))⁻¹ ≤ _
      rw [← ENNReal.ofReal_inv_of_pos (hpos x)]
      apply ENNReal.ofReal_le_ofReal
      have hh := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hB x hx)) hp.le
      simpa only [perelmanDensity, mul_inv_rev, Real.exp_neg, inv_inv, div_eq_mul_inv] using hh
    _ = _ := withDensity_const _

/-- A finite weighted integral of a nonnegative observable on the sublevel
controls its reference integral and proves reference integrability as well. -/
theorem integrableOn_and_setIntegral_le_perelmanWeightedMeasure
    (μ : Measure X) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) {f : X → ℝ} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) {B : ℝ} (hB : ∀ x ∈ s, f x ≤ B)
    {F : X → ℝ} (hF : ∀ x, 0 ≤ F x)
    (hFI : IntegrableOn F s (perelmanWeightedMeasure μ n τ f)) :
    IntegrableOn F s μ ∧ (∫ x in s, F x ∂μ) ≤
      (Real.exp B / perelmanDensityPrefactor n τ) *
        ∫ x in s, F x ∂perelmanWeightedMeasure μ n τ f := by
  have hd := restrict_le_perelmanWeightedMeasure_of_potential_le μ n hτ hf hs hB
  have hC : 0 ≤ Real.exp B / perelmanDensityPrefactor n τ :=
    div_nonneg (Real.exp_pos _).le (prefactor_pos n hτ).le
  have hh := integrable_and_integral_le_of_le_smul_withDensity
    (μ := (perelmanWeightedMeasure μ n τ f).restrict s) (ν := μ.restrict s)
    (w := fun _ => (1 : ℝ)) hC measurable_const (fun _ => zero_le_one) hF
    (by simpa only [ENNReal.ofReal_one, withDensity_const, one_smul] using hd)
    (by simpa only [one_mul, IntegrableOn] using hFI)
  simpa only [one_mul, IntegrableOn] using hh

end DifferentialGeometry.PDE.RicciFlow.Entropy
