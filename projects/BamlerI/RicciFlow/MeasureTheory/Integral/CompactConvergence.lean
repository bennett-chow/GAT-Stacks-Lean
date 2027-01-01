/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lower semicontinuity of mass from compactly supported tests

The cutoff argument permits infinite mass and needs no tail hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported

namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Compact test convergence gives the global mass lower bound on a locally compact
sigma-compact space, with infinite masses allowed. -/
theorem measure_univ_le_liminf_of_compact_tests
    (μ : Measure X) (a : ℕ → ℝ≥0∞)
    (tests : C_c(X, ℝ) → ℕ → ℝ≥0∞)
    (hconv : ∀ f, (∀ x, f x ∈ Icc 0 1) →
      Tendsto (tests f) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂μ)))
    (hle : ∀ f, (∀ x, f x ∈ Icc 0 1) → ∀ n, tests f n ≤ a n) :
    μ univ ≤ liminf a atTop := by
  have hK (K : Set X) (hK : IsCompact K) : μ K ≤ liminf a atTop := by
    obtain ⟨f, hfK, hfc, -, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let fc : C_c(X, ℝ) := ⟨f, hfc⟩
    have hlow : μ K ≤ ∫⁻ x, ENNReal.ofReal (fc x) ∂μ := by
      calc
        μ K = ∫⁻ x in K, ENNReal.ofReal (fc x) ∂μ := by
          have heq : ∀ᵐ x ∂μ.restrict K, ENNReal.ofReal (fc x) = 1 := by
            filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
            change ENNReal.ofReal (f x) = 1
            rw [hfK hx]
            simp
          rw [lintegral_congr_ae heq]
          simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
    exact hlow.trans <| by
      rw [← (hconv fc hf01).liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall (hle fc hf01))
  calc
    μ univ = ⨆ n, μ (compactCovering X n) := by
      rw [← Monotone.measure_iUnion (compactCovering_subset X), iUnion_compactCovering]
    _ ≤ _ := iSup_le fun n => hK _ (isCompact_compactCovering X n)

end MeasureTheory
