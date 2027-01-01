/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.Localization
import RicciFlow.Analysis.IntegralKernel.MeasureTransfer

/-!
# A closed time carrier for the original weighted spacetime measure

The integration measure remains supported on the original time interval.
A larger closed carrier may expose open endpoint neighborhoods without changing
the measure, actual integrals, integral iterates, or canonical resolvent.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ENNReal NNReal
namespace MeasureTheory
variable {M : Type*} [MeasurableSpace M]

/-- Include a closed time carrier in the original spacetime. -/
def timeSlabEmbedding (A B : ℝ) (p : Icc A B × M) : ℝ × M := (p.1.val, p.2)

/-- The closed time inclusion is a genuine measurable embedding. -/
theorem measurableEmbedding_timeSlab (A B : ℝ) :
    MeasurableEmbedding (timeSlabEmbedding (M := M) A B) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id

/-- Pull back the original weighted measure to a closed time carrier. -/
def timeSlabMeasure (μ : Measure M) (a b : ℝ) (ρ : ℝ × M → ℝ≥0) (A B : ℝ) :
    Measure (Icc A B × M) := (spacetimeMeasure μ a b ρ).comap (timeSlabEmbedding A B)

/-- Enlarging the carrier preserves exactly the original weighted measure. -/
theorem map_timeSlabMeasure (μ : Measure M) [SFinite μ] (a b : ℝ)
    (ρ : ℝ × M → ℝ≥0) (A B : ℝ) (hAB : Icc a b ⊆ Icc A B) :
    (timeSlabMeasure μ a b ρ A B).map (timeSlabEmbedding A B) = spacetimeMeasure μ a b ρ := by
  rw [timeSlabMeasure, (measurableEmbedding_timeSlab A B).map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [spacetimeMeasure_ae_time_mem μ a b ρ] with p hp
  exact ⟨(⟨p.1, hAB hp⟩, p.2), rfl⟩

/-- The actual slice-mass estimate makes the closed-carrier measure finite. -/
theorem timeSlabMeasure_isFiniteMeasure (μ : Measure M) [SFinite μ]
    (a b V : ℝ) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (A B : ℝ) : IsFiniteMeasure (timeSlabMeasure μ a b ρ A B) := by
  let := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  dsimp only [timeSlabMeasure]
  infer_instance

/-- Genuine integrability is equivalent under the actual carrier inclusion. -/
theorem integrable_timeSlabMeasure_iff (μ : Measure M) [SFinite μ] (a b : ℝ)
    (ρ : ℝ × M → ℝ≥0) (A B : ℝ) (hAB : Icc a b ⊆ Icc A B)
    {F : Type*} [NormedAddCommGroup F] (f : ℝ × M → F) :
    Integrable (fun p => f (timeSlabEmbedding A B p)) (timeSlabMeasure μ a b ρ A B) ↔
      Integrable f (spacetimeMeasure μ a b ρ) := by
  rw [← map_timeSlabMeasure μ a b ρ A B hAB]
  exact (measurableEmbedding_timeSlab A B).integrable_map_iff.symm

/-- The actual integral does not change when the time carrier is enlarged. -/
theorem integral_timeSlabMeasure (μ : Measure M) [SFinite μ] (a b : ℝ)
    (ρ : ℝ × M → ℝ≥0) (A B : ℝ) (hAB : Icc a b ⊆ Icc A B)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × M → F) :
    (∫ p, f (timeSlabEmbedding A B p) ∂timeSlabMeasure μ a b ρ A B) =
      ∫ p, f p ∂spacetimeMeasure μ a b ρ := by
  rw [← map_timeSlabMeasure μ a b ρ A B hAB]
  exact ((measurableEmbedding_timeSlab A B).integral_map f).symm

/-- Every actual integral iterate agrees under the same measure-preserving inclusion. -/
theorem leftKernelIterate_timeSlabMeasure (μ : Measure M) [SFinite μ] (a b : ℝ)
    (ρ : ℝ × M → ℝ≥0) (A B : ℝ) (hAB : Icc a b ⊆ Icc A B)
    (E : (ℝ × M) → (ℝ × M) → ℝ) (n : ℕ) (p q : Icc A B × M) :
    leftKernelIterate (timeSlabMeasure μ a b ρ A B)
        (fun x y => E (timeSlabEmbedding A B x) (timeSlabEmbedding A B y)) n p q =
      leftKernelIterate (spacetimeMeasure μ a b ρ) E n
        (timeSlabEmbedding A B p) (timeSlabEmbedding A B q) := by
  rw [← map_timeSlabMeasure μ a b ρ A B hAB]
  simpa only [leftKernelIterateWithSeed_self] using
    (leftKernelIterateWithSeed_map_of_measurableEmbedding
    (timeSlabMeasure μ a b ρ A B) (timeSlabEmbedding A B) (measurableEmbedding_timeSlab A B)
    E E n p q).symm

/-- The canonical alternating resolvent is the same actual scalar sum on either carrier. -/
theorem leftKernelResolvent_timeSlabMeasure (μ : Measure M) [SFinite μ] (a b : ℝ)
    (ρ : ℝ × M → ℝ≥0) (A B : ℝ) (hAB : Icc a b ⊆ Icc A B)
    (E : (ℝ × M) → (ℝ × M) → ℝ) (p q : Icc A B × M) :
    leftKernelResolvent (timeSlabMeasure μ a b ρ A B)
        (fun x y => E (timeSlabEmbedding A B x) (timeSlabEmbedding A B y)) p q =
      leftKernelResolvent (spacetimeMeasure μ a b ρ) E
        (timeSlabEmbedding A B p) (timeSlabEmbedding A B q) := by
  apply tsum_congr
  intro n
  rw [leftKernelIterate_timeSlabMeasure μ a b ρ A B hAB]

end MeasureTheory
