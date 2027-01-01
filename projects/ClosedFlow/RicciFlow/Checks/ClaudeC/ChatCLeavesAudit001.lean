/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop17LinkMassReduction
import RicciFlow.Bamler.Structure.FactorTenEntropyScales
import RicciFlow.Bamler.Structure.FactorTenLinkPolygon

/-! # PaperLean audit of Chat C leaves

Full types and transitive axioms. PaperLean evidence only; the official
stages were not run, at the user's direction.
-/

set_option linter.style.setOption false
set_option linter.style.longLine false
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000

#print RicciFlow.Bamler.Structure.gaussianConeDensity
#print RicciFlow.Bamler.Structure.OrientedUnitLinkGaussianMass
#print RicciFlow.Bamler.Structure.UnitOneSplitStaticOrientedLinkMassProduction
#check @RicciFlow.Bamler.Structure.area_le_of_gaussian_cone_mass
#check @RicciFlow.Bamler.Structure.unitOneSplitStaticOrientedSurfaceBoundProduction_of_linkMassProduction
#check @RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_oriented_link_mass_production
#check @RicciFlow.Bamler.Structure.eventually_tenfold_curvature_of_vanishing_entropy_scales
#check @RicciFlow.Bamler.Structure.false_of_cyclic_equal_angle_polygon
#check @RicciFlow.Bamler.Structure.false_of_cyclic_equal_chord_polygon
#print axioms RicciFlow.Bamler.Structure.area_le_of_gaussian_cone_mass
#print axioms RicciFlow.Bamler.Structure.OrientedUnitLinkGaussianMass.toBound
#print axioms RicciFlow.Bamler.Structure.unitOneSplitStaticOrientedSurfaceBoundProduction_of_linkMassProduction
#print axioms RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_oriented_link_mass_production
#print axioms RicciFlow.Bamler.Structure.eventually_tenfold_curvature_of_vanishing_entropy_scales
#print axioms RicciFlow.Bamler.Structure.false_of_cyclic_equal_angle_polygon
#print axioms RicciFlow.Bamler.Structure.false_of_cyclic_equal_chord_polygon
