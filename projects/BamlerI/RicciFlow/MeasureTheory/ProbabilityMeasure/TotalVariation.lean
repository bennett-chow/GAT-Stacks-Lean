/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Probability-normalized total variation

The distance is half the canonical signed-difference variation. The measurable-set
supremum, a maximizing measurable set, and the density L1 formula are proved.
Density comparisons allow an infinite reference measure.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

namespace SignedMeasure
/-- A signed measure of mass zero has equal positive and negative total masses. -/
theorem posPart_real_univ_eq_negPart_of_mass_zero (σ : SignedMeasure X)
    (hσ : σ univ = 0) :
    σ.toJordanDecomposition.posPart.real univ = σ.toJordanDecomposition.negPart.real univ := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] at hσ
  exact sub_eq_zero.mp hσ

/-- For a signed measure of mass zero, either Jordan mass is half its total variation. -/
theorem half_totalVariation_real_univ_eq_posPart (σ : SignedMeasure X)
    (hσ : σ univ = 0) :
    σ.totalVariation.real univ / 2 = σ.toJordanDecomposition.posPart.real univ := by
  rw [totalVariation, measureReal_add_apply,
    σ.posPart_real_univ_eq_negPart_of_mass_zero hσ]
  ring

theorem abs_apply_le_half_totalVariation (σ : SignedMeasure X)
    (hσ : σ univ = 0) {A : Set X} (hA : MeasurableSet A) :
    |σ A| ≤ σ.totalVariation.real univ / 2 := by
  rw [σ.apply_eq_posPart_real_sub_negPart_real hA,
    σ.half_totalVariation_real_univ_eq_posPart hσ]
  have hp := measureReal_mono (μ := σ.toJordanDecomposition.posPart) (subset_univ A)
  have hn := measureReal_mono (μ := σ.toJordanDecomposition.negPart) (subset_univ A)
  have he := σ.posPart_real_univ_eq_negPart_of_mass_zero hσ
  have hp0 := measureReal_nonneg (μ := σ.toJordanDecomposition.posPart) (s := A)
  have hn0 := measureReal_nonneg (μ := σ.toJordanDecomposition.negPart) (s := A)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem exists_measurable_apply_eq_half_totalVariation (σ : SignedMeasure X)
    (hσ : σ univ = 0) :
    ∃ A : Set X, MeasurableSet A ∧ σ A = σ.totalVariation.real univ / 2 := by
  obtain ⟨S, hS, _, _, hp, hn⟩ := σ.toJordanDecomposition.exists_compl_positive_negative
  refine ⟨Sᶜ, hS.compl, ?_⟩
  rw [σ.apply_eq_posPart_real_sub_negPart_real hS.compl,
    σ.half_totalVariation_real_univ_eq_posPart hσ]
  have hp0 : σ.toJordanDecomposition.posPart.real S = 0 := by
    simp only [measureReal_def, hp, ENNReal.toReal_zero]
  have hn0 : σ.toJordanDecomposition.negPart.real Sᶜ = 0 := by
    simp only [measureReal_def, hn, ENNReal.toReal_zero]
  have hc := measureReal_add_measureReal_compl (μ := σ.toJordanDecomposition.posPart) hS
  linarith
end SignedMeasure

namespace ProbabilityMeasure
/-- Probability-normalized total variation: half the canonical signed-difference variation. -/
def totalVariationDist (μ ν : ProbabilityMeasure X) : ℝ :=
  (((μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure).totalVariation).real univ / 2


private theorem signedDiff_univ (μ ν : ProbabilityMeasure X) :
    ((μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure) univ = 0 := by
  rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ]
  simp only [probReal_univ, sub_self]

theorem totalVariationDist_nonneg (μ ν : ProbabilityMeasure X) :
    0 ≤ totalVariationDist μ ν :=
  div_nonneg measureReal_nonneg (by norm_num)

theorem abs_measureReal_sub_le_totalVariationDist (μ ν : ProbabilityMeasure X)
    {A : Set X} (hA : MeasurableSet A) :
    |(μ : Measure X).real A - (ν : Measure X).real A| ≤ totalVariationDist μ ν := by
  simpa only [totalVariationDist, Measure.toSignedMeasure_sub_apply hA] using
    SignedMeasure.abs_apply_le_half_totalVariation
      ((μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure)
      (signedDiff_univ μ ν) hA

theorem exists_measurable_eq_totalVariationDist (μ ν : ProbabilityMeasure X) :
    ∃ A : Set X, MeasurableSet A ∧
      (μ : Measure X).real A - (ν : Measure X).real A = totalVariationDist μ ν := by
  obtain ⟨A,hA,he⟩ := SignedMeasure.exists_measurable_apply_eq_half_totalVariation
    ((μ : Measure X).toSignedMeasure - (ν : Measure X).toSignedMeasure) (signedDiff_univ μ ν)
  exact ⟨A,hA,by simpa only [totalVariationDist, Measure.toSignedMeasure_sub_apply hA] using he⟩

theorem totalVariationDist_le_iff (μ ν : ProbabilityMeasure X) (C : ℝ) :
    totalVariationDist μ ν ≤ C ↔ ∀ A : Set X, MeasurableSet A →
      |(μ : Measure X).real A - (ν : Measure X).real A| ≤ C := by
  constructor
  · intro h A hA
    exact (abs_measureReal_sub_le_totalVariationDist μ ν hA).trans h
  · intro h
    obtain ⟨A,hA,he⟩ := exists_measurable_eq_totalVariationDist μ ν
    have hb := h A hA
    rw [he, abs_of_nonneg (totalVariationDist_nonneg μ ν)] at hb
    exact hb

theorem totalVariationDist_eq_sSup (μ ν : ProbabilityMeasure X) :
    totalVariationDist μ ν = sSup
      {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
        r = |(μ : Measure X).real A - (ν : Measure X).real A|} := by
  apply Eq.symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨A,hA,he⟩ := exists_measurable_eq_totalVariationDist μ ν
    exact ⟨A,hA,by rw [he,abs_of_nonneg (totalVariationDist_nonneg μ ν)]⟩
  · rintro r ⟨A,hA,rfl⟩
    exact abs_measureReal_sub_le_totalVariationDist μ ν hA

theorem totalVariationDist_self (μ : ProbabilityMeasure X) :
    totalVariationDist μ μ = 0 := by
  simp only [totalVariationDist, sub_self, SignedMeasure.totalVariation_zero,
    Measure.real, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_div]

theorem totalVariationDist_comm (μ ν : ProbabilityMeasure X) :
    totalVariationDist μ ν = totalVariationDist ν μ := by
  apply le_antisymm
  · apply (totalVariationDist_le_iff _ _ _).mpr
    intro A hA
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_totalVariationDist ν μ hA
  · apply (totalVariationDist_le_iff _ _ _).mpr
    intro A hA
    rw [abs_sub_comm]
    exact abs_measureReal_sub_le_totalVariationDist μ ν hA

theorem totalVariationDist_triangle (μ ν ξ : ProbabilityMeasure X) :
    totalVariationDist μ ξ ≤ totalVariationDist μ ν + totalVariationDist ν ξ := by
  apply (totalVariationDist_le_iff _ _ _).mpr
  intro A hA
  exact (abs_sub_le _ _ _).trans
    (add_le_add (abs_measureReal_sub_le_totalVariationDist μ ν hA)
      (abs_measureReal_sub_le_totalVariationDist ν ξ hA))

theorem totalVariationDist_le_one (μ ν : ProbabilityMeasure X) :
    totalVariationDist μ ν ≤ 1 := by
  apply (totalVariationDist_le_iff _ _ _).mpr
  intro A hA
  have hm0 := measureReal_nonneg (μ := (μ : Measure X)) (s := A)
  have hn0 := measureReal_nonneg (μ := (ν : Measure X)) (s := A)
  have hm := measureReal_le_one (μ := (μ : Measure X)) (s := A)
  have hn := measureReal_le_one (μ := (ν : Measure X)) (s := A)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem totalVariationDist_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    totalVariationDist μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    have hh := abs_measureReal_sub_le_totalVariationDist μ ν hA
    rw [h] at hh
    have he : (μ : Measure X).real A = (ν : Measure X).real A :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he
  · rintro rfl
    exact totalVariationDist_self μ

end ProbabilityMeasure

/-- The real total mass of the variation of an integrable density is its L1 integral.
The reference measure need not be finite. -/
theorem totalVariation_real_withDensityᵥ {ρ : Measure X} {f : X → ℝ}
    (hf : Integrable f ρ) :
    (SignedMeasure.totalVariation (ρ.withDensityᵥ f)).real univ = ∫ x, |f x| ∂ρ := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hf]
  simp only [measureReal_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  simpa only [Real.norm_eq_abs] using
    (integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable).symm

private theorem withDensityᵥ_eq_probability_signed
    (μ : ProbabilityMeasure X) {ρ : Measure X} {f : X → ℝ}
    (hf : Integrable f ρ) (hpos : 0 ≤ᵐ[ρ] f)
    (hμ : (μ : Measure X) = ρ.withDensity (fun x => ENNReal.ofReal (f x))) :
    ρ.withDensityᵥ f = (μ : Measure X).toSignedMeasure := by
  have hfmeas : AEMeasurable (fun x => ENNReal.ofReal (f x)) ρ :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂ρ) ≠ ∞ := by
    have h := measure_ne_top (μ : Measure X) univ
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have he := withDensityᵥ_toReal hfmeas hfinite
  have hae : (fun x => (ENNReal.ofReal (f x)).toReal) =ᵐ[ρ] f := by
    filter_upwards [hpos] with x hx using ENNReal.toReal_ofReal hx
  rw [WithDensityᵥEq.congr_ae hae] at he
  simpa only [← hμ] using he

namespace ProbabilityMeasure
/-- Probability TV equals half the density L1 difference, also for infinite
reference measures such as Euclidean Lebesgue measure. -/
theorem totalVariationDist_eq_half_integral_abs_sub
    (μ ν : ProbabilityMeasure X) {ρ : Measure X} {f g : X → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf0 : 0 ≤ᵐ[ρ] f) (hg0 : 0 ≤ᵐ[ρ] g)
    (hμ : (μ : Measure X) = ρ.withDensity (fun x => ENNReal.ofReal (f x)))
    (hν : (ν : Measure X) = ρ.withDensity (fun x => ENNReal.ofReal (g x))) :
    totalVariationDist μ ν = (∫ x, |f x - g x| ∂ρ) / 2 := by
  rw [totalVariationDist, ← withDensityᵥ_eq_probability_signed μ hf hf0 hμ,
    ← withDensityᵥ_eq_probability_signed ν hg hg0 hν, ← withDensityᵥ_sub hf hg,
    totalVariation_real_withDensityᵥ (hf.sub hg)]
  rfl

end ProbabilityMeasure
end MeasureTheory

namespace MeasureTheory
/-- For a zero-mean density, a measurable sign region carries half its L1 mass. -/
theorem half_integral_abs_eq_setIntegral_of_sign
    {X : Type*} [MeasurableSpace X] {ρ : Measure X} {f : X → ℝ}
    (hf : Integrable f ρ) (hzero : ∫ x, f x ∂ρ = 0)
    {A : Set X} (hA : MeasurableSet A)
    (hpos : ∀ᵐ x ∂ρ.restrict A, 0 ≤ f x)
    (hneg : ∀ᵐ x ∂ρ.restrict Aᶜ, f x ≤ 0) :
    (∫ x, |f x| ∂ρ)/2 = ∫ x in A, f x ∂ρ := by
  have hz := integral_add_compl hA hf
  rw [hzero] at hz
  have ha := integral_add_compl hA hf.abs
  have h₁ : (∫ x in A, |f x| ∂ρ) = ∫ x in A, f x ∂ρ :=
    integral_congr_ae (hpos.mono fun x hx => abs_of_nonneg hx)
  have h₂ : (∫ x in Aᶜ, |f x| ∂ρ) = -(∫ x in Aᶜ, f x ∂ρ) := by
    rw [← integral_neg]
    exact integral_congr_ae (hneg.mono fun x hx => abs_of_nonpos hx)
  rw [h₁,h₂] at ha
  linarith
end MeasureTheory
