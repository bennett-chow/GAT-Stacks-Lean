/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Forward heat flows under parabolic rescaling

Transport forward heat values by the existing parabolic time and slice maps.
The actual transition-kernel identities prove rowwise integrability and the
heat reproduction law. Values and their pairing with conjugate probabilities
are unchanged; only the underlying metric and time scales change.
-/

open MeasureTheory Set
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Transport an actual forward heat flow through the existing parabolic
rescaling, with no rescaling of its scalar values. -/
noncomputable def HeatFlow.parabolicRescale (v : F.HeatFlow)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) : (F.parabolicRescale c t₀).HeatFlow where
  value t x := v.value (parabolicPreTime t) x.val
  integrable s t hst x := by
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t).surjective x
    rw [F.parabolicRescale_kernel_apply c t₀ hst]
    exact (integrable_map_equiv (F.parabolicRescaleEquiv c t₀ s) _).mpr
      (v.integrable _ _ (parabolicPreTime_le_iff.mpr hst) x)
  reproduction s t hst x := by
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t).surjective x
    rw [F.parabolicRescale_kernel_apply c t₀ hst,
      integral_map_equiv (F.parabolicRescaleEquiv c t₀ s)]
    exact v.reproduction _ _ (parabolicPreTime_le_iff.mpr hst) x

/-- The rescaled value is the original value at the original time and point. -/
@[simp] theorem HeatFlow.parabolicRescale_value (v : F.HeatFlow)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) (t : parabolicTimes I c t₀)
    (x : (F.parabolicRescale c t₀).Slice t) :
    (v.parabolicRescale c t₀).value t x = v.value (parabolicPreTime t) x.val := rfl

/-- Forward/conjugate heat pairing is unchanged by the actual parabolic maps.
This is a change-of-variables identity, also valid for totalized integrals. -/
theorem HeatFlow.integral_parabolicRescale (v : F.HeatFlow) (μ : F.ConjugateHeatFlow)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) (t : parabolicTimes I c t₀) :
    (∫ x, (v.parabolicRescale c t₀).value t x
      ∂((μ.parabolicRescale F c t₀).probability t).toMeasure) =
        ∫ x, v.value (parabolicPreTime t) x
          ∂(μ.probability (parabolicPreTime t)).toMeasure := by
  change (∫ x, v.value (parabolicPreTime t) x.val
    ∂((μ.probability (parabolicPreTime t)).map (F.parabolicRescaleEquiv c t₀ t)).toMeasure) = _
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map_equiv (F.parabolicRescaleEquiv c t₀ t)]
  rfl

end Bamler.MetricFlow
