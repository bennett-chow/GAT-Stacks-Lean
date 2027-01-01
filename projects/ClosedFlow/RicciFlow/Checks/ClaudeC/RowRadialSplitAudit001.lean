/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting

/-! # PaperLean audit of row radial splitting over its two children

PaperLean evidence only; the official stages were not run.
-/

set_option linter.style.longLine false

#check @RicciFlow.Bamler.Structure.rowRadialSplitting_of_children
#print axioms RicciFlow.Bamler.Structure.rowRadialSplitting_of_children
#print axioms RicciFlow.Bamler.Structure.IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
