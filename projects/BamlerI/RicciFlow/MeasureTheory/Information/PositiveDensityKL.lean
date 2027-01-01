/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!
# Canonical KL of positive compact densities

Actual change of density, absolute continuity and Radon-Nikodym likelihood
are proved. Compactness supplies integrability for the canonical KL formula.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InformationTheory
open scoped Topology ENNReal
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (μ : Measure X) (f g : X → ℝ)
  (hf : Continuous f) (hg : Continuous g) (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x)
include hf hg hgpos
omit [CompactSpace X] in
/-- The actual ratio changes one positive continuous density into another. -/
theorem withDensity_change_density_of_positive :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      (μ.withDensity (fun x => ENNReal.ofReal (g x))).withDensity
        (fun x => ENNReal.ofReal (f x/g x)) := by
  have hr : Measurable (fun x => f x/g x) :=
    (hf.div hg (fun x => (hgpos x).ne')).measurable
  rw [← withDensity_mul μ hg.measurable.ennreal_ofReal hr.ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (hgpos x).le]
  congr 1
  field_simp [(hgpos x).ne']

omit [CompactSpace X] in
/-- Positive continuous densities give actual absolute continuity. -/
theorem withDensity_absolutelyContinuous_of_positive :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) ≪
      μ.withDensity (fun x => ENNReal.ofReal (g x)) := by
  rw [withDensity_change_density_of_positive μ f g hf hg hgpos]
  exact withDensity_absolutelyContinuous _ _

include hfpos in
omit [CompactSpace X] in
/-- The canonical likelihood ratio is the actual positive density ratio. -/
theorem llr_withDensity_of_positive
    [IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (g x)))] :
    llr (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) =ᵐ[
        μ.withDensity (fun x => ENNReal.ofReal (f x))] (fun x => Real.log (f x/g x)) := by
  apply (withDensity_absolutelyContinuous_of_positive μ f g hf hg hgpos).ae_le
  filter_upwards [Measure.rnDeriv_withDensity
    (μ.withDensity (fun x => ENNReal.ofReal (g x)))
    ((hf.div hg (fun x => (hgpos x).ne')).measurable.ennreal_ofReal)] with x hx
  simp only [Pi.div_apply] at hx
  change Real.log (((μ.withDensity (fun x => ENNReal.ofReal (f x))).rnDeriv
    (μ.withDensity (fun x => ENNReal.ofReal (g x)))) x).toReal = _
  rw [withDensity_change_density_of_positive μ f g hf hg hgpos,hx]
  rw [ENNReal.toReal_ofReal (div_pos (hfpos x) (hgpos x)).le]

include hfpos in
/-- Actual compact positive probability densities have finite canonical KL,
with no ambiguity from a nonintegrable or singular totalization. -/
theorem klDiv_withDensity_of_positive
    [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x)))]
    [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (g x)))] :
    klDiv (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) =
        ENNReal.ofReal (∫ x, Real.log (f x/g x)
          ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  have he := llr_withDensity_of_positive μ f g hf hg hfpos hgpos
  have hi := ((hf.div hg (fun x => (hgpos x).ne')).log
    (fun x => (div_pos (hfpos x) (hgpos x)).ne')).integrable_of_hasCompactSupport
      (μ := μ.withDensity (fun x => ENNReal.ofReal (f x))) (HasCompactSupport.of_compactSpace _)
  rw [klDiv_of_ac_of_integrable (withDensity_absolutelyContinuous_of_positive μ f g hf hg hgpos)
    (hi.congr he.symm),integral_congr_ae he]
  simp only [probReal_univ,add_sub_cancel_right]
end MeasureTheory
