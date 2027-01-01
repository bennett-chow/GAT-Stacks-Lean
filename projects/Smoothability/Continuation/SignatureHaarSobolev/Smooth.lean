import Continuation.SignatureHaarSobolev.Jets
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! A smooth scalar representative from every Sobolev order in chart basis Haar measure. -/
noncomputable section

open TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {u : E → ℝ}

/-- A scalar in every Sobolev order for any additive Haar normalization agrees on Ω almost
everywhere with a smooth function. The conclusion uses the same measure as the hypothesis. -/
theorem exists_contDiffOn_ae_eq_of_forall_Wkp_addHaar {μ : Measure E} [μ.IsAddHaarMeasure]
    (h : ∀ m, ∃ w : Wkp μ Ω 2 m, Wkp.value m w =ᵐ[μ.restrict Ω] u) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[μ.restrict Ω] g := by
  have he := ae_restrict_eq_of_addHaar μ (volume : Measure E) (Ω : Set E)
  have hvol (m : ℕ) : ∃ w : Wkp (volume : Measure E) Ω 2 m,
      Wkp.value m w =ᵐ[volume.restrict (Ω : Set E)] u := by
    obtain ⟨w, hw⟩ := h m
    obtain ⟨z, hz⟩ := exists_Wkp_value_ae_eq_of_addHaar (volume : Measure E) m w
    rw [he] at hw
    exact ⟨z, hz.trans hw⟩
  obtain ⟨g, hg, hu⟩ := exists_contDiffOn_ae_eq_of_forall_wkp hvol
  exact ⟨g, hg, by rwa [he]⟩

/-- The same smooth representative applies to the chart measure normalized by the actual
finite basis, in all dimensions including zero. -/
theorem exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
    (h : ∀ m, ∃ w : Wkp (Module.finBasis ℝ E).addHaar Ω 2 m,
      Wkp.value m w =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω] u) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g Ω ∧ u =ᵐ[(Module.finBasis ℝ E).addHaar.restrict Ω] g :=
  exists_contDiffOn_ae_eq_of_forall_Wkp_addHaar h

end Smoothability
