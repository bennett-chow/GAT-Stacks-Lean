/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassBoundLocalProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceDensityMassProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailParent

/-! # The glue mass bound and the regular slice at an age, over the whole-sequence input

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a), (f),
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

* `codimTwoBadRowGlueMassBound : CodimTwoBadRowGlueMassBoundStatement E n`, from the local
  bound (`codimTwoBadRowGlueMassBoundLocal`) and the finite cover
  (`codimTwoBadRowGlueMassBound_of_local`).
* `codimTwoBadRowGlueMass : CodimTwoBadRowGlueMassStatement E n`
  (`codimTwoBadRowGlueMass_of_bound`).
* `codimTwoRegularSliceAtAge_of_whole`: `CodimTwoRegularSliceAtAgeStatement E n` over the single
  input `LimitRowSpacetimeWholeSequenceStatement' E` (Lane B), via
  `codimTwoRegularSliceAtAge_of_tailChildren` with `limitRowConvergentPointFloor`,
  `codimTwoBadRowGluePotential` and `codimTwoBadRowGlueMass`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The glue mass bound** (`CodimTwoBadRowGlueMassBoundStatement`), unconditionally. -/
theorem codimTwoBadRowGlueMassBound {n : ℕ} : CodimTwoBadRowGlueMassBoundStatement.{u} E n :=
  codimTwoBadRowGlueMassBound_of_local codimTwoBadRowGlueMassBoundLocal

/-- **The mass and density bound** (`CodimTwoBadRowGlueMassStatement`), unconditionally. -/
theorem codimTwoBadRowGlueMass {n : ℕ} : CodimTwoBadRowGlueMassStatement.{u} E n :=
  codimTwoBadRowGlueMass_of_bound codimTwoBadRowGlueMassBound

/-- **The regular slice at an age** (`CodimTwoRegularSliceAtAgeStatement`) over the
whole-sequence input `LimitRowSpacetimeWholeSequenceStatement'`. -/
theorem codimTwoRegularSliceAtAge_of_whole {n : ℕ}
    (hwhole : LimitRowSpacetimeWholeSequenceStatement'.{u} E) :
    CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_tailChildren hwhole limitRowConvergentPointFloor
    codimTwoBadRowGluePotential codimTwoBadRowGlueMass

end RicciFlow.Bamler.Structure
