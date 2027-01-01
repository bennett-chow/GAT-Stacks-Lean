import RicciFlow.Bamler.Structure.ConeLimitConeLinkMeasure

/-! Axiom audit (Claude C): the Einstein-link and cone-measure children of
`hessianConeStructure_of_children`, and their consumer. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The two proved children plug into the frozen Hessian-to-cone closure. -/
theorem RicciFlow.Bamler.Structure.hessianConeStructure_of_chart_orientation_audit
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k m : ℕ} (hchart : HessianConeChartStatement.{u} E k m)
    (hor : ConeLinkOrientationStatement.{u} E k m) :
    HessianConeStructureStatement.{u} E k m :=
  hessianConeStructure_of_children hchart (coneLinkEinstein k m) (coneMeasure k m) hor

#print axioms RicciFlow.Bamler.Structure.coneLinkEinstein
#print axioms RicciFlow.Bamler.Structure.coneMeasure
#print axioms RicciFlow.Bamler.Structure.hessianConeStructure_of_chart_orientation_audit
