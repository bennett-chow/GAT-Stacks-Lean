import RicciFlow.Bamler.Structure.Prop17ConeEngineAssembly
/-! Axiom audit of the cone-engine k = 1 assembly (Chat C). -/
set_option linter.style.setOption false
set_option linter.style.longLine false
open RicciFlow.Bamler.Structure
#check @unitOneSplitStaticRadiusBound_of_splitConeLimit
#print SplitConeLimitStatement
#print axioms unitOneSplitStaticRadiusBound_of_splitConeLimit
#print axioms SplitStaticLimit.gaussianMeasure_univ_le_one
#print axioms SplitConeLimit.coneMass_le_one
#print axioms area_le_of_split_cone_mass_one
#print axioms NormalizedTwoSplitRows.toSplitStaticRows
#print axioms SplitStaticRows.hasRegularKernelSlab
