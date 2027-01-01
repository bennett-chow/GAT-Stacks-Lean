/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Compatibility and restriction of local Lp limits

Vanishing seminorms along any filter survive decreasing the measure. The
original sequential domain-restriction and overlap-uniqueness APIs are retained.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace MeasureTheory
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}

/-- Vanishing Lp seminorms along any filter remain vanishing after decreasing
 the measure. No integrability, finiteness, or exponent restriction is needed. -/
theorem tendsto_eLpNorm_zero_mono_measure
    {ι : Type*} {l : Filter ι} {f : ι → X → F} {p : ℝ≥0∞} {ν : Measure X}
    (hν : ν ≤ μ) (h : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun _ => eLpNorm_mono_measure _ hν)

/-- Strong Lᵖ convergence restricts to every smaller domain. -/
theorem tendsto_eLpNorm_sub_restrict_of_subset
    {us : ℕ → X → F} {v : X → F} {p : ℝ≥0∞} {U V : Set X} (hVU : V ⊆ U)
    (h : Tendsto (fun i => eLpNorm (fun x => us i x - v x) p (μ.restrict U))
      atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun x => us i x - v x) p (μ.restrict V)) atTop (𝓝 0) :=
  tendsto_eLpNorm_zero_mono_measure (Measure.restrict_mono_set μ hVU) h

/-- Two local strong Lᵖ limits of the same sequence agree a.e. on their overlap. -/
theorem ae_eq_on_inter_of_tendsto_eLpNorm
    {us : ℕ → X → F} {v w : X → F} {p : ℝ≥0∞} (hp : p ≠ 0) {U V : Set X}
    (hv : Tendsto (fun i => eLpNorm (fun x => us i x - v x) p (μ.restrict U))
      atTop (𝓝 0))
    (hw : Tendsto (fun i => eLpNorm (fun x => us i x - w x) p (μ.restrict V))
      atTop (𝓝 0)) : v =ᵐ[μ.restrict (U ∩ V)] w := by
  have hv' := tendsto_eLpNorm_sub_restrict_of_subset (V := U ∩ V) inter_subset_left hv
  have hw' := tendsto_eLpNorm_sub_restrict_of_subset (V := U ∩ V) inter_subset_right hw
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm hp hv')
    (tendstoInMeasure_of_tendsto_eLpNorm hp hw')
end MeasureTheory
