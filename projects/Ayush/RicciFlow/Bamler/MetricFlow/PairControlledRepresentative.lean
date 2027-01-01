/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFutureRepresentative
import RicciFlow.Bamler.MetricFlow.PairControlledIsometry
/-! # Fully defined representatives retaining the exact controlled bounds -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u
variable {I J : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
open Classical in
/-- The actual Remark7.2 representative retains ALL exact Definition7.1
bounds, the original scale and profile, and an actual J-retaining pair isometry. -/
theorem CompactnessBounds.exists_full_representative
    {P : MetricFlowPair.{u} I} (hP : P.CompactnessBounds J H V b r)
    (hI : OrdConnected I) (hbounded : BddAbove I) :
    ∃ Q : MetricFlowPair.{u} I,
      Q.times = (if sSup I ∈ J then I else I \ {sSup I}) ∧
      Q.CompactnessBounds J H V b r ∧ P.IsAEIsometricOn Q J := by
  obtain ⟨Q,hQtimes,hQ,e,he⟩ :=
    P.exists_remark_7_2_representative hP.concentrated hI hbounded hP.fully
  exact ⟨Q,hQtimes,hP.of_concentrated_aeIsometry hI hbounded e he hQ,e,he⟩
end Bamler.MetricFlowPair
