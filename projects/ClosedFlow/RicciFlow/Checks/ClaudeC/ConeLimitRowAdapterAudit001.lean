import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
/-! Axiom audit of the cone-limit row adapter (Chat C). -/
set_option linter.style.setOption false
set_option linter.style.longLine false
open RicciFlow.Bamler.Structure.ClosedUnitRicciSource
#check @isRicciFlowOn_kernelSlab
#check @isEvolvingHeatKernelOn_kernelSlab
#check @kernelSlabConjugate_probability
#check @kernelSlabPair_compactnessBounds
#print axioms isRicciFlowOn_kernelSlab
#print axioms isEvolvingHeatKernelOn_kernelSlab
#print axioms kernelSlabConjugate_probability
#print axioms kernelSlabFlow_isHConcentrated
#print axioms kernelSlabPair_isFullyDefinedOn
#print axioms kernelSlabPair_compactnessBounds
#print axioms kernelSlabPair_hasSingletonSlice
