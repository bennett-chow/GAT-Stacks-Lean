/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
/-! # The actual comparison coupling as a probability measure -/
open MeasureTheory ProbabilityTheory Set
universe u v w
namespace Bamler.MetricFlow.Correspondence.AdmissibleComparison
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
/-- Bundle the actual terminal coupling with its proved probability property. -/
noncomputable def couplingProbability (B : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ B.exceptional : Set ℝ)) :
    ProbabilityMeasure ((F i).Slice (C.leftTime i j (B.commonTime t)) ×
      (F j).Slice (C.rightTime i j (B.commonTime t))) :=
  ⟨B.coupling t, (B.isCoupling t).isProbabilityMeasure⟩
/-- Bundling does not change the original coupling measure. -/
@[simp] theorem coe_couplingProbability (B : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ B.exceptional : Set ℝ)) :
    (B.couplingProbability t : Measure _) = B.coupling t := rfl
end Bamler.MetricFlow.Correspondence.AdmissibleComparison
