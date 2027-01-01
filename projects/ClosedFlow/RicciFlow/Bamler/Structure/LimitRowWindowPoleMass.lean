/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeCoverNullAe
import RicciFlow.Bamler.Structure.NashRowPoleMass

/-! # The pole mass bound on limit-row windows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673), on
limit-row windows: the frozen `LimitRowWindowPoleMassStatement E` (`SpacetimeCoverNullAe.lean`)
is the window specialization of the proved primed statement `nashRowPoleMass'`
(`NashRowPoleMass.lean`), with `τ₀ = 1`, the window rows `limitRowWindowNashSupportRow'` and the
top bound `0`, as in `limitRowWindowNullAe_of_prime`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The pole mass bound on limit-row windows** (`Lem_nu_Pstar_bound`, l.4668–4673): the
frozen `LimitRowWindowPoleMassStatement E`, the window specialization of `nashRowPoleMass'`. -/
theorem limitRowWindowPoleMass : LimitRowWindowPoleMassStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hS t hlater
  exact nashRowPoleMass' (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
    (∅ ∩ Ioo a 0) hS 1 Y one_pos (limitRowWindowNashSupportRow' Z φ R M a)
    ⟨0, fun _ => le_rfl⟩ t hlater

end RicciFlow.Bamler.Structure
