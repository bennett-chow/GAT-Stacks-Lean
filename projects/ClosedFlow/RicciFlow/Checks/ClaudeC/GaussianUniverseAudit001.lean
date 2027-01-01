import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverseProof
/-! Axiom audit of the universe-polymorphic chart Gaussian assemblies (Chat C). -/
set_option linter.style.setOption false
set_option linter.style.longLine false
open RicciFlow.Bamler.Structure
#check @chartKernelGaussianAsymptoticsU_of_children
#print axioms chartKernelGaussianAsymptoticsU_of_children
#check @chartKernelNashLocalU_of_asymptoticsU
#print axioms chartKernelNashLocalU_of_asymptoticsU
#check @chartKernelNashLocalU_of_children
#print axioms chartKernelNashLocalU_of_children
