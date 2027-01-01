/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Lipschitz
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Separation and weak convergence for the dual Wasserstein distance

Convergence in dual Wasserstein distance implies weak convergence along a
countably generated filter. The Borel assumption then gives separation of
probability measures, including on pseudometric spaces. We use Mathlib's
existing weak topology and install no new metric or topology instance.

The converse needs additional assumptions, for example compactness; it is
not asserted by this module.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory Filter
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Convergence in dual distance implies weak convergence along countably generated filters. -/
theorem tendsto_of_wassersteinOne_tendsto_zero {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun i => wassersteinOne (μs i) μ) l (𝓝 0)) :
    Tendsto μs l (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let f' : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hL.continuous⟩ C hC
  apply tendsto_iff_edist_tendsto_0.mpr
  have hm : Tendsto (fun i => (L : ℝ≥0∞) * wassersteinOne (μs i) μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => bot_le) (fun i => edist_integral_le_lipschitz_mul_wassersteinOne (μs i) μ f' hL)

variable [BorelSpace X]

omit [OpensMeasurableSpace X] in
/-- Bounded Lipschitz tests separate Borel probability measures. -/
@[simp] theorem wassersteinOne_eq_zero_iff (μ ν : ProbabilityMeasure X) :
    wassersteinOne μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) :=
      tendsto_of_wassersteinOne_tendsto_zero (by simpa only [h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    exact tendsto_nhds_unique tendsto_const_nhds ht
  · rintro rfl
    exact wassersteinOne_self μ

end MeasureTheory.ProbabilityMeasure
