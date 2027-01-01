/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! Axiom audit (Claude A): child (a) `CentredLimitSpaceTimeChartFamilyStatement` over
(a1) `CentredChartFamilyCoordSmoothStatement` and (a2) `CentredChartFamilyJetBoundStatement`
(`CentredLimitSpaceTimeChartFamilyChildren.lean`), with the proved Theorem 9.31 inputs. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.centredLimitSpaceTimeChartFamily_of_children
#print axioms RicciFlow.Bamler.Structure.centredLimitSpaceTimeChartFamily_of_children
#print axioms RicciFlow.Bamler.Structure.stSliceOfMaps
#print axioms RicciFlow.Bamler.Structure.stChartWindowTime_coe_of_mem
#print axioms RicciFlow.Bamler.Structure.continuous_stChartWindowTime
#print axioms RicciFlow.Bamler.Structure.continuous_stChartWindowPoint
#print axioms RicciFlow.Bamler.Structure.continuous_stChartSlice
#print axioms RicciFlow.Bamler.Structure.limitRowSpacetimeWholeSequence'
#print axioms RicciFlow.Bamler.Structure.limitRowGlueMapsCoreTendsto'
#print axioms RicciFlow.Bamler.Structure.limitRowGlueFloorsWorldline
#print axioms RicciFlow.Bamler.Structure.limitRowRegularStar
#print axioms RicciFlow.Bamler.Structure.centredChartFamilyCoordSmooth
#print axioms RicciFlow.Bamler.Structure.centredLimitSpaceTimeChartFamily_of_jetBound
