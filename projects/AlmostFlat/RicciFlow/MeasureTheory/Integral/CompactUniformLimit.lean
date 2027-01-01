/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular

/-! # Integrals of uniform limits on compact sets -/

open Filter MeasureTheory Set
open scoped Topology

/-- Uniform convergence of continuous functions on a compact set implies
convergence of their actual set integrals for a locally finite Borel measure. -/
theorem TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn
    {X E : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {F : ℕ → X → E} {f : X → E} {K : Set X}
    (hlim : TendstoUniformlyOn F f atTop K) (hK : IsCompact K)
    (hF : ∀ n, ContinuousOn (F n) K) :
    Tendsto (fun n => ∫ x in K, F n x ∂μ) atTop (𝓝 (∫ x in K, f x ∂μ)) := by
  have hf : ContinuousOn f K := hlim.continuousOn (Eventually.of_forall hF).frequently
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm
  have hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ ≤ C + 1 :=
    (uniformContinuous_norm.comp_tendstoUniformlyOn hlim).eventually_forall_le
      (show C < C + 1 by linarith) (by simpa [upperBounds] using hC)
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => (hF n).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · exact ⟨C + 1, hbound.mono fun n hn =>
      (ae_restrict_mem hK.measurableSet).mono fun x hx => hn x hx⟩
  · exact (ae_restrict_mem hK.measurableSet).mono fun x hx => hlim.tendsto_at hx
