/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLinesChildren

/-! Axiom audit (Claude A): the split of (S2′) `CentredPastTiedLinesStatement'`
(Bamler III arXiv:2009.03243v2, Theorem 15.50 (v), TeX l.5390–5434 and 7131): the closer over
leaves (a), (b), (c), and the proved base-row splitting transfer. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms CentredPastRows.baseRow_split
#print axioms centredPastTiedLines'_of_children

/-- Consumer check: the closer feeds the primed spacetime-splitting closer's (S2′) slot. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ha : CentredPastBaseChangeTransportStatement.{0} E)
    (hb : LimitRowTiedSplittingLinesStatement.{0} E)
    (hc : LimitRowRegularReachStatement.{0} E) : CentredPastTiedLinesStatement'.{0} E :=
  centredPastTiedLines'_of_children ha hb hc
