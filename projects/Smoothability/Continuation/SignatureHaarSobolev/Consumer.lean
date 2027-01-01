import Continuation.SignatureHaarSobolev.All
import IndexTheory.Donaldson.Model4

/-! One smooth representative for chart Haar and Euclidean volume on the four-model. -/
noncomputable section
open MeasureTheory TopologicalSpace Smoothability TauCeti IndexTheory.Donaldson
open scoped ContDiff
example (Ω : Opens Model4) (u : Model4 → ℝ)
    (h : ∀ m, ∃ w : Wkp (Module.finBasis ℝ Model4).addHaar Ω 2 m,
      Wkp.value m w =ᵐ[(Module.finBasis ℝ Model4).addHaar.restrict Ω] u) :
    ∃ q : Model4 → ℝ, ContDiffOn ℝ ∞ q Ω ∧
      u =ᵐ[(Module.finBasis ℝ Model4).addHaar.restrict Ω] q ∧ u =ᵐ[volume.restrict Ω] q := by
  obtain ⟨q, hq, hu⟩ := exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar h
  refine ⟨q, hq, hu, ?_⟩
  rwa [← ae_restrict_eq_of_addHaar (Module.finBasis ℝ Model4).addHaar volume (Ω : Set Model4)]
