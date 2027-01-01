/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FactorTenLinkPolygonLimit

/-! # PaperLean audit of the approximate polygon circle test

PaperLean evidence only; the official stages were not run, at the user's direction.
-/

set_option linter.style.longLine false

#check @RicciFlow.Bamler.Structure.false_of_tendsto_cyclic_chords
#print axioms RicciFlow.Bamler.Structure.false_of_tendsto_cyclic_chords
