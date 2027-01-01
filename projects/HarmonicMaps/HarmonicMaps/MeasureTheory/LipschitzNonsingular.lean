/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.LipschitzDistortion
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Nonsingularity of inverse Lipschitz homeomorphisms

The actual pushforward Haar measure is absolutely continuous by quantitative
Lipschitz distortion. Restriction transports arbitrary a.e. predicates between
sets mapped into one another, including a.e. target constraints for Sobolev
maps. No finite-total-measure or measurable-target assumption is required.
-/

section

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Inverse Lipschitzness makes an actual finite-dimensional source
homeomorphism nonsingular for any additive Haar measure. -/
theorem Homeomorph.quasiMeasurePreserving_of_lipschitz_symm
    (Φ : E ≃ₜ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : ℝ≥0} (hK : LipschitzWith K Φ.symm) :
    Measure.QuasiMeasurePreserving Φ μ μ := by
  have ha : AntilipschitzWith K Φ := by
    intro x y
    simpa only [Φ.symm_apply_apply] using hK (Φ x) (Φ y)
  exact ⟨Φ.continuous.measurable,
    Measure.absolutelyContinuous_of_le_smul
      (ha.map_addHaar_le μ Φ.continuous.measurable)⟩

/-- An a.e. predicate on a target source set pulls back along the same actual
homeomorphism to any source set it maps there. Specializing P(x) to u(x)∈N
transports a target constraint without assuming N measurable or closed. -/
theorem Homeomorph.ae_comp_restrict_of_lipschitz_symm
    (Φ : E ≃ₜ E) (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : ℝ≥0} (hK : LipschitzWith K Φ.symm) {S T : Set E}
    (hmaps : MapsTo Φ S T) {P : E → Prop}
    (hP : ∀ᵐ x ∂μ.restrict T, P x) :
    ∀ᵐ x ∂μ.restrict S, P (Φ x) :=
  ((Φ.quasiMeasurePreserving_of_lipschitz_symm μ hK).restrict hmaps).ae hP

end

end
