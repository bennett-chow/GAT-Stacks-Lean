/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability of locally continuous coefficients against compact tests -/

open MeasureTheory Set

/-- Only continuity on the testing domain is needed to integrate a coefficient
against a continuous compactly supported scalar test inside that domain. -/
theorem ContinuousOn.integrable_smul_of_hasCompactSupport
    {X F : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {U : Set X} {f : X → F} (hf : ContinuousOn f U)
    {ψ : X → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x • f x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    (s := tsupport ψ) (fun x hx => ?_)).mp
  · exact (hψ.continuousOn.smul (hf.mono hs)).integrableOn_compact hc
  · apply subset_tsupport ψ
    change ψ x • f x ≠ 0 at hx
    exact fun hz => hx (by rw [hz, zero_smul])
