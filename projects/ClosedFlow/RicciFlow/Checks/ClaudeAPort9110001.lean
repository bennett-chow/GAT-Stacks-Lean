/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalDistanceExpansionAllDimensions
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticOriginal
import RicciFlow.Bamler.Structure.AlmostEuclideanSplittingOriginal

/-!
# Axiom check: ported Bamler III Propositions 9.1, 10.1 and 10.8

Prints the axiom closure of the headline declarations recorded in the ledger rows
`Prop9.1`, `Prop10.1` and `Prop10.8`, ported from the main checkout.
-/

open RicciFlow.Bamler.Structure

#print axioms IsAlmostSelfsimilar.wassersteinOne_le_on_interval_all_dimensions
#print axioms IsAlmostSelfsimilar.wassersteinOne_le
#print axioms IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles_on_interval
#print axioms IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles
#print axioms exists_weakSplittingMap_of_separated_selfsimilar_poles_on_interval_of_lt_finrank
#print axioms exists_weakSplittingMap_of_separated_selfsimilar_poles_at_scale
