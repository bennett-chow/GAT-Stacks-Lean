/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairCauchyLimit
import RicciFlow.Bamler.MetricFlow.PairQuotientMetric
/-! # Completeness of the intrinsic metric-flow-pair space -/
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPairSpace
open Filter
open scoped Topology ENNReal
universe u
variable {A J : Set ℝ}

/-- Journal Theorem5.18, sequential form: every Cauchy sequence in the
EXISTING almost-always-isometry quotient converges for its established intrinsic
extended metric. Actual representatives and an actual limit pair are constructed.
The proof works for arbitrary ambient time sets, hence for the paper's intervals. -/
theorem exists_limit_of_cauchySeq (p : ℕ → MetricFlowPairSpace.{u} A J)
    (hp : CauchySeq p) : ∃ q, Tendsto p atTop (𝓝 q) := by
  choose P hP heq using fun n => exists_representative (p n)
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      MetricFlowPair.fDistance (P i) (P j) J ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hp (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.mpr hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh := (hN i hi j hj).le
    rw [← heq i, ← heq j] at hh
    exact hh
  obtain ⟨Q, hQ, hlim⟩ := MetricFlowPair.exists_limit_of_cauchy P hc
  refine ⟨ofPair Q hQ, tendsto_iff_edist_tendsto_0.mpr ?_⟩
  convert hlim using 1
  funext n
  rw [← heq n]
  rfl

/-- Journal Theorem5.18: the established intrinsic extended metric on the
existing space of metric flow pairs retaining J is complete. -/
noncomputable instance instCompleteSpace : CompleteSpace (MetricFlowPairSpace.{u} A J) :=
  EMetric.complete_of_cauchySeq_tendsto exists_limit_of_cauchySeq
end Bamler.MetricFlowPairSpace
