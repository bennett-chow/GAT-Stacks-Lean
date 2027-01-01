/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Actual reference change for a real weighted measure

The canonical Radon--Nikodym density moves an actual real weight to
an absolutely continuous reference. Signed weights are interpreted by
ofReal on both sides; no integrability or positive lower bound is needed.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
/-- A real weight on an absolutely continuous measure has its actual common-reference density. -/
theorem withDensity_ofReal_eq_withDensity_rnDeriv_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] (hac : μ ≪ ν)
    {F : Ω → ℝ} (hF : AEMeasurable F ν) :
    μ.withDensity (fun x => ENNReal.ofReal (F x)) =
      ν.withDensity (fun x => ENNReal.ofReal ((μ.rnDeriv ν x).toReal * F x)) := by
  nth_rw 1 [← Measure.withDensity_rnDeriv_eq μ ν hac]
  rw [← withDensity_mul₀ (μ.measurable_rnDeriv ν).aemeasurable hF.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
  simp only [Pi.mul_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx.ne]
end MeasureTheory

