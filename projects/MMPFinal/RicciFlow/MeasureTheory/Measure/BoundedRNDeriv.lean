/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Constant domination bounds the Radon--Nikodym derivative

The reference measure is sigma-finite; the dominated measure and the
extended domination constant require no extra finiteness assumptions.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory.Measure
/-- Domination by a constant multiple bounds the actual Radon--Nikodym derivative. -/
theorem rnDeriv_le_const_of_le_smul
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [SigmaFinite ν]
    {C : ℝ≥0∞} (h : μ ≤ C • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ C := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    fun s _ _ => ?_
  rw [setLIntegral_const, ← smul_eq_mul, ← smul_apply]
  exact (setLIntegral_rnDeriv_le s).trans (h s)
end MeasureTheory.Measure

