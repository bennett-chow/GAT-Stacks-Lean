import RicciFlow.Bamler.Structure.ConeLimitRowSliceWindowIdentities

/-! Axiom audit (Claude C): the two window children `RowSliceWindowHessianStatement` and
`RowSliceWindowGramStatement` of `ConeLimitRowSliceLimitIdentities.lean`, closed in
`ConeLimitRowSliceWindowIdentities.lean` over the limit-passage child
`RowSliceWindowDefectLimitStatement`, which is itself closed over the measure child
`RowSliceChartMeasureStatement` and the integrand child `RowSliceChartIntegrandStatement`. -/

universe u uE

open RicciFlow.Bamler.Structure in
/-- The closures have exactly the frozen types. -/
example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} :
    (RowSliceChartMeasureStatement.{u} E k → RowSliceChartIntegrandStatement.{u} E k →
      RowSliceWindowHessianStatement.{u} E k ∧ RowSliceWindowGramStatement.{u} E k) ∧
    (RowSliceWindowDefectLimitStatement.{u} E k →
      RowSliceWindowHessianStatement.{u} E k ∧ RowSliceWindowGramStatement.{u} E k) :=
  ⟨fun hm hi => ⟨rowSliceWindowHessian_of_chartChildren hm hi,
      rowSliceWindowGram_of_chartChildren hm hi⟩,
    fun hl => ⟨rowSliceWindowHessian_of_children hl, rowSliceWindowGram_of_children hl⟩⟩

#print RicciFlow.Bamler.Structure.RowSliceChartMeasureStatement
#print RicciFlow.Bamler.Structure.RowSliceChartIntegrandStatement
#print axioms RicciFlow.Bamler.Structure.rowSliceWindowHessian_of_chartChildren
#print axioms RicciFlow.Bamler.Structure.rowSliceWindowGram_of_chartChildren
#print axioms RicciFlow.Bamler.Structure.rowSliceWindowHessian_of_children
#print axioms RicciFlow.Bamler.Structure.rowSliceWindowGram_of_children
#print axioms RicciFlow.Bamler.Structure.rowSliceWindowDefectLimit_of_children
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.window_coordinateHessian_small
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.window_coordinateGram_small
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.coordinateIntegrands_integrable
#print axioms RicciFlow.Bamler.Structure.eq_zero_of_chartBoxIntegrals
#print axioms RicciFlow.Bamler.Structure.RowSliceWindow.defects_continuousOn
#print axioms RicciFlow.Bamler.Structure.floor_mul_setLIntegral_le
