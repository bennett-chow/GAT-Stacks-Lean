import RicciFlow.Analysis.ODE.FlowSmoothDependenceFD
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmoothFD
import RicciFlow.Bamler.Structure.ConeLimitParallelTranslationFD

/-! Axiom audit (Lane C): finite-dimensional smooth dependence of local flows, its manifold
consumers, the refactored cores, and the parallel translation action over the radial child. -/

#print axioms RicciFlow.Analysis.ODE.flowSmoothDependenceFD
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_localFlow_of_flowAt
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_localFlow
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_localFlow_fd
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_timeDependent_localFlow_of_flowAt
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_timeDependent_localFlow
#print axioms RicciFlow.Analysis.Manifold.exists_smooth_timeDependent_localFlow_fd
#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesTranslation_of_radial_of_flowAt
#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesTranslation_of_radial
#print axioms RicciFlow.Bamler.Structure.parallelCoordinatesTranslation_of_radialChild
