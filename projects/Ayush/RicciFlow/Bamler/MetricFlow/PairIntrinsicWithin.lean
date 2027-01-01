/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFamilyComparison
import RicciFlow.Bamler.MetricFlow.PairStarGluing
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
/-! # Intrinsic distance and convergence from arbitrary family correspondences -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
universe u v w
/-- The intrinsic distance of any two actual pairs is bounded by their
within-distance in ANY common family correspondence, with arbitrary ambient universe. -/
theorem fDistance_le_fDistanceWithin_family {ι : Type w} {A J : Set ℝ}
    (P : ι → MetricFlowPair.{u} A)
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A) (a b : ι) :
    fDistance (P a) (P b) J ≤ C.fDistanceWithin a b (P a).conjugate (P b).conjugate J := by
  apply MetricFlow.Correspondence.le_fDistanceWithin
  intro r B
  let f : Bool → ι := fun q => if q then b else a
  exact fDistance_le_of_family_comparison (fun q => P (f q)) (C.reindex f) (B.reindex f)

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
universe u v
/-- Within-convergence over the common ambient domain implies intrinsic
convergence with exactly the same retained set. -/
theorem ConvergesWithin.tendsto_fDistance
    {A J : Set ℝ} {P : ℕ → MetricFlowPair.{u} A} {Q : MetricFlowPair.{u} A}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (sequenceFamily P Q o).flow) A}
    (h : ConvergesWithin (sequenceFamily P Q) C J) :
    Tendsto (fun n => fDistance (P n) Q J) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2
    (fun _ => bot_le)
    (fun n => fDistance_le_fDistanceWithin_family (sequenceFamily P Q) C (some n) none)
end Bamler.MetricFlowPair
