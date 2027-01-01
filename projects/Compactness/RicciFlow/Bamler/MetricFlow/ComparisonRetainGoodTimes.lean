/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
/-! # Designate any actual nonexceptional comparison times -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
/-- Redesignate any nonexceptional times, retaining the identical actual couplings. -/
def AdmissibleComparison.retainGoodTimes
    {C : Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (B : C.AdmissibleComparison i j μ ν J r) {K : Set ℝ} (hK : K ⊆ A \ B.exceptional) :
    C.AdmissibleComparison i j μ ν K r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset, hK,
    B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
end Bamler.MetricFlow.Correspondence
