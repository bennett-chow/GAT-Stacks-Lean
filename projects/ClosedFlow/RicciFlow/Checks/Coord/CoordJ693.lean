import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabTraceIdentityProof

/-! Axiom check for job J693: (Gb-2a) `WeakBckwdsRowTraceDefectStatement` proved
(`weakBckwdsRowTraceDefect`); (Gb-2b) `LimitRowTracePassageStatement` over (2b-F)
`LimitRowTraceChartFatouStatement` and (2b-C) `LimitChartTraceTimeContinuityStatement`; (Gb-2)
over (2b-F), (2b-C); (G-b) over (w3b-loc), (2b-F), (2b-C). The `example`s check the theorems'
types against the frozen nodes. -/

universe u

open RicciFlow.Bamler.Structure

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    WeakBckwdsRowTraceDefectStatement.{u} E :=
  weakBckwdsRowTraceDefect

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    LimitRowTracePassageStatement.{u} E :=
  limitRowTracePassage_of_children hfat hcont

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialTraceStatement.{u} E :=
  weakBckwdsDevSlabPotentialTrace_of_traceChildren hfat hcont

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hw3b : RiemannianChartJacobianImageLocalStatement.{0, u, u} E)
    (hfat : LimitRowTraceChartFatouStatement.{u} E)
    (hcont : LimitChartTraceTimeContinuityStatement.{u}) :
    WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E :=
  weakBckwdsDevSlabPotentialSelfSimilar_of_openLeaves hw3b hfat hcont

#print axioms limitRowTraceDefect_le_tensorError
#print axioms weakBckwdsRowTraceDefect
#print axioms limitRowTracePassage_of_children
#print axioms weakBckwdsDevSlabPotentialTrace_of_traceChildren
#print axioms weakBckwdsDevSlabPotentialSelfSimilar_of_openLeaves
