/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientUniverse
/-! # The slice-distance bounds from an actual comparison -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
namespace Bamler.MetricFlow.Correspondence.AdmissibleComparison
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}
/-- The pushed distinguished probabilities have transport cost bounded by the
cross-distance cost of this actual retained coupling. -/
theorem wassersteinOnePrimal_le_coupling_cost (D : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ D.exceptional : Set ℝ)) :
    wassersteinOnePrimal
      ((μ.probability (C.leftTime i j (D.commonTime t))).map
        (C.embedding i ⟨t, (D.defined t.2).1⟩))
      ((ν.probability (C.rightTime i j (D.commonTime t))).map
        (C.embedding j ⟨t, (D.defined t.2).2⟩)) ≤
      ∫⁻ p, edist (C.embedding i ⟨t, (D.defined t.2).1⟩ p.1)
        (C.embedding j ⟨t, (D.defined t.2).2⟩ p.2) ∂D.coupling t :=
  wassersteinOnePrimal_map_le_coupling_cost _ _ (D.isCoupling t)
    (C.isometry_embedding i _) (C.isometry_embedding j _)
/-- Ambient transport of the distinguished probabilities is at most the radius. -/
theorem wassersteinOnePrimal_le (D : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ D.exceptional : Set ℝ)) :
    wassersteinOnePrimal
      ((μ.probability (C.leftTime i j (D.commonTime t))).map
        (C.embedding i ⟨t, (D.defined t.2).1⟩))
      ((ν.probability (C.rightTime i j (D.commonTime t))).map
        (C.embedding j ⟨t, (D.defined t.2).2⟩)) ≤ ENNReal.ofReal r :=
  (D.wassersteinOnePrimal_le_coupling_cost t).trans (D.coupling_cost_le t)
/-- Intrinsic slice distance is bounded by transport in the actual ambient,
whose universe and metric geometry are unrestricted. -/
theorem gromovWassersteinOne_le_wassersteinOnePrimal
    (D : C.AdmissibleComparison i j μ ν J r) (t : (A \ D.exceptional : Set ℝ)) :
    gromovWassersteinOne (μ.probability (C.leftTime i j (D.commonTime t)))
      (ν.probability (C.rightTime i j (D.commonTime t))) ≤
    wassersteinOnePrimal
      ((μ.probability (C.leftTime i j (D.commonTime t))).map
        (C.embedding i ⟨t, (D.defined t.2).1⟩))
      ((ν.probability (C.rightTime i j (D.commonTime t))).map
        (C.embedding j ⟨t, (D.defined t.2).2⟩)) :=
  gromovWassersteinOne_le_of_isometries_any_universe _ _
    (C.isometry_embedding i _) (C.isometry_embedding j _)
/-- Every retained slice has Gromov--Wasserstein distance at most the radius. -/
theorem gromovWassersteinOne_le (D : C.AdmissibleComparison i j μ ν J r)
    (t : (A \ D.exceptional : Set ℝ)) :
    gromovWassersteinOne (μ.probability (C.leftTime i j (D.commonTime t)))
      (ν.probability (C.rightTime i j (D.commonTime t))) ≤ ENNReal.ofReal r :=
  (D.gromovWassersteinOne_le_wassersteinOnePrimal t).trans (D.wassersteinOnePrimal_le t)
end Bamler.MetricFlow.Correspondence.AdmissibleComparison
