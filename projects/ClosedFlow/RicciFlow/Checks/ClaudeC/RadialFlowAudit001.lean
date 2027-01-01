import RicciFlow.Bamler.Structure.ConeLimitRadialTranslationFlow

/-! Axiom audit (Claude C): the radial translation flow closed over the generic commuting flow
action and the vanishing of the brackets of `∇q / 2` and the `∇yₐ` on `{q > 0}`. -/

open RicciFlow.Bamler.Structure in
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k m : ℕ) (hG : RicciFlow.Analysis.Manifold.CommutingFlowActionStatement.{0})
    (hB : RadialFieldsCommuteStatement.{0} E k) :
    RadialTranslationFlowStatement.{0} E k m :=
  radialTranslationFlow_of_children hG hB

#print axioms RicciFlow.Bamler.Structure.radialTranslationFlow_of_children
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.exists_isMIntegralCurve_of_rates
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.inner_gradFun_coordinate
#print axioms RicciFlow.Bamler.Structure.SplitStaticLimit.jointField_bracket
