/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import Mathlib.MeasureTheory.Integral.Prod

/-! # Exact Euclidean first-coordinate slicing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace RicciFlow.Analysis.Integration.Measure
private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

/-- The first coordinate and remaining coordinates, in the order used by scalar
coarea. The inverse inserts the level as the first coordinate. -/
def euclideanHeadTail (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (ℝ × (Fin n → ℝ)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).trans
    (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).symm

@[simp]
theorem euclideanHeadTail_symm_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    (euclideanHeadTail n).symm p = WithLp.toLp 2 (Fin.cons p.1 p.2) := rfl

/-- This split preserves the actual Euclidean volume with no dimensional factor. -/
theorem measurePreserving_euclideanHeadTail (n : ℕ) :
    MeasurePreserving (euclideanHeadTail n) volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  have hs := MeasureTheory.Measure.measurePreserving_swap
    (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure ℝ))
  convert hs.comp (EuclideanSpace.measurePreserving_tail_prod_head n) using 1
  funext x
  rfl

/-- Euclidean integrability is equivalent to integrability in level and slice
coordinates. -/
theorem integrable_euclideanHeadTail_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => f (WithLp.toLp 2 (Fin.cons p.1 p.2)))
      ((volume : Measure ℝ).prod volume) ↔ Integrable f volume := by
  have h := (measurePreserving_euclideanHeadTail n).integrable_comp_emb
    (euclideanHeadTail n).toHomeomorph.isClosedEmbedding.measurableEmbedding
    (g := fun p => f ((euclideanHeadTail n).symm p))
  simp only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] at h
  simpa only [euclideanHeadTail_symm_apply] using h.symm

/-- Exact scalar Fubini formula in Euclidean first-coordinate slices. -/
theorem integral_eq_euclidean_slices {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ s : ℝ, ∫ y : Fin n → ℝ, f (WithLp.toLp 2 (Fin.cons s y)) := by
  have hi := (integrable_euclideanHeadTail_iff f).mpr hf
  have he := (measurePreserving_euclideanHeadTail n).integral_comp
    (euclideanHeadTail n).toHomeomorph.isClosedEmbedding.measurableEmbedding
    (fun p => f ((euclideanHeadTail n).symm p))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at he
  exact he.trans (integral_prod _ hi)

/-- Tonelli slicing for nonnegative observables, including infinite integrals.
This form supports localization and null exceptional-value arguments. -/
theorem lintegral_eq_euclidean_slices {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, f (WithLp.toLp 2 (Fin.cons s y)) := by
  have hm : Measurable (fun p => f ((euclideanHeadTail n).symm p)) :=
    hf.comp (euclideanHeadTail n).symm.continuous.measurable
  have he := (measurePreserving_euclideanHeadTail n).lintegral_comp hm
  simp only [ContinuousLinearEquiv.symm_apply_apply] at he
  exact he.trans (lintegral_prod _ hm.aemeasurable)

end RicciFlow.Analysis.Integration.Measure
