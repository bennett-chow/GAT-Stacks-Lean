import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Changing the positive constant normalization of additive Haar measure in weak derivatives. -/
noncomputable section

open Set Filter TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal NNReal Distributions Topology

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Restricted additive Haar measures have identical almost-everywhere sets under any choice
of positive normalization. -/
theorem ae_restrict_eq_of_addHaar (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (s : Set E) : ae (μ.restrict s) = ae (ν.restrict s) := by
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, Measure.restrict_smul,
    Measure.ae_smul_measure_eq (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne']

/-- An Lᵖ representative remains in Lᵖ after renormalizing additive Haar. -/
theorem memLp_restrict_of_addHaar {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {μ : Measure E} (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {u : E → F} {s : Set E} (hu : MemLp u p (μ.restrict s)) : MemLp u p (ν.restrict s) := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ, Measure.restrict_smul]
  exact hu.smul_measure_nnreal

private theorem locallyIntegrableOn_smul_nnreal {X F : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (c : ℝ≥0) {u : X → F} {s : Set X} (h : LocallyIntegrableOn u s μ) :
    LocallyIntegrableOn u s (c • μ) := by
  intro x hx
  obtain ⟨t, ht, hi⟩ := h x hx
  refine ⟨t, ht, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact (show Integrable u (μ.restrict t) from hi).smul_measure_nnreal

/-- Every weak Fréchet derivative remains the same after renormalizing additive Haar.
The same positive scalar multiplies both sides of each distributional test identity. -/
theorem hasWeakFDerivOn_of_addHaar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {Ω : Opens E} {u : E → F} {D : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u D) :
    HasWeakFDerivOn ν Ω u D := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ]
  apply hasWeakFDerivOn_iff.mpr
  intro v
  have h := hu.hasWeakLineDerivOn v
  apply hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨h.completeSpace, locallyIntegrableOn_smul_nnreal _ h.locallyIntegrableOn,
    locallyIntegrableOn_smul_nnreal _ h.locallyIntegrableOn_deriv, fun φ => ?_⟩
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    h.integral_lineDeriv_smul_eq_neg_integral_smul φ, smul_neg]

end Smoothability
