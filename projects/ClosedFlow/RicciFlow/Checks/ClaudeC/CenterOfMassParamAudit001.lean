/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParam

/-! # PaperLean audit of the frozen parametrised centre-of-mass statements

PaperLean evidence only; the official stages were not run, at the user's direction.
-/

open RicciFlow.Analysis.Manifold

#print ParamCenterOfMassSmoothStatement
#print ParamCenterOfMassConvergenceStatement
#check @ParamCenterOfMassSmoothStatement
#check @ParamCenterOfMassConvergenceStatement
#print coordEDist
#print coordCenterEnergy
#print IsCoordMetricOn
#print axioms ParamCenterOfMassSmoothStatement
#print axioms ParamCenterOfMassConvergenceStatement
#print axioms coordEDist_univ
#print axioms isCoordMetricOn_mul
#print axioms mapCInfConvergenceOnCompacts_const
#print axioms convergence_hypotheses_flat
