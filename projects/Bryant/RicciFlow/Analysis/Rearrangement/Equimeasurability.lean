/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.Canonical
import RicciFlow.Analysis.Integration.Measure.PositiveDistribution
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Exact mass and entropy of the specified spherical rearrangement -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace RicciFlow.Analysis.Rearrangement
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- The actual positive-value pushforwards are equal, retaining every plateau
atom of the original function. -/
theorem positiveDistribution_decreasingRearrangement {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M) :
    positiveDistribution volume (decreasingRearrangement n μ u M) =
      positiveDistribution μ u := by
  symm
  apply positiveDistribution_eq_of_superlevels μ volume hu.measurable
    (measurable_decreasingRearrangement n μ u hM) (measure_superlevel_lt_top μ hc le_rfl)
  intro s hs
  exact (measure_superlevel_decreasingRearrangement μ hn hu hc hM hupper hs).symm

/-- Every measurable observable vanishing at zero has the same integral on the
source and its specified rearrangement, including observables with either sign. -/
theorem integral_decreasingRearrangement {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hupos : ∀ x, 0 ≤ u x) {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M)
    {F : ℝ → ℝ} (hF : Measurable F) (hzero : F 0 = 0) :
    ∫ x, F (decreasingRearrangement n μ u M x) = ∫ x, F (u x) ∂μ :=
  integral_eq_of_positiveDistribution_eq volume μ
    (measurable_decreasingRearrangement n μ u hM) hu.measurable
    (fun x => (decreasingRearrangement_mem_Icc n μ u hM x).1) hupos
    (positiveDistribution_decreasingRearrangement μ hn hu hc hM hupper) hF hzero

/-- Integrability of a measurable zero-preserving observable is exactly
preserved. No regularity or Lipschitz bound for the rearrangement is assumed. -/
theorem integrable_decreasingRearrangement_iff {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hupos : ∀ x, 0 ≤ u x) {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M)
    {F : ℝ → ℝ} (hF : Measurable F) (hzero : F 0 = 0) :
    Integrable (fun x => F (decreasingRearrangement n μ u M x)) volume ↔
      Integrable (fun x => F (u x)) μ := by
  rw [← integrable_positiveDistribution_iff volume
    (measurable_decreasingRearrangement n μ u hM)
    (fun x => (decreasingRearrangement_mem_Icc n μ u hM x).1) hF hzero,
    positiveDistribution_decreasingRearrangement μ hn hu hc hM hupper,
    integrable_positiveDistribution_iff μ hu.measurable hupos hF hzero]

/-- A continuous zero-preserving observable is integrable for both functions;
compact support of the source proves finiteness, including entropy at zero. -/
theorem integrable_decreasingRearrangement_of_continuous {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hupos : ∀ x, 0 ≤ u x) {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M)
    {F : ℝ → ℝ} (hF : Continuous F) (hzero : F 0 = 0) :
    Integrable (fun x => F (decreasingRearrangement n μ u M x)) volume := by
  apply (integrable_decreasingRearrangement_iff μ hn hu hc hupos hM hupper
    hF.measurable hzero).mpr
  exact (hF.comp hu).integrable_of_hasCompactSupport (hc.comp_left hzero)

/-- Exact squared mass equality for the canonical rearrangement. -/
theorem integral_sq_decreasingRearrangement {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hupos : ∀ x, 0 ≤ u x) {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M) :
    ∫ x, decreasingRearrangement n μ u M x ^ 2 = ∫ x, u x ^ 2 ∂μ :=
  integral_decreasingRearrangement μ hn hu hc hupos hM hupper
    (measurable_id.pow_const 2) (by simp)

/-- Exact squared entropy equality, with the continuous value zero at zero. -/
theorem integral_sq_log_decreasingRearrangement {n : ℕ} (hn : 0 < n)
    {u : X → ℝ} (hu : Continuous u) (hc : HasCompactSupport u)
    (hupos : ∀ x, 0 ≤ u x) {M : ℝ} (hM : 0 ≤ M) (hupper : ∀ x, u x ≤ M) :
    ∫ x, decreasingRearrangement n μ u M x ^ 2 *
      Real.log (decreasingRearrangement n μ u M x ^ 2) =
      ∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ :=
  integral_decreasingRearrangement μ hn hu hc hupos hM hupper
    (Real.continuous_mul_log.comp (continuous_id.pow 2)).measurable (by simp)

end RicciFlow.Analysis.Rearrangement
