/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialDefects

/-! # PaperLean audit of the window-defect children

PaperLean evidence only. Axiom closures of the continuity child, the row regularity, the
limit passage over the chart-convergence child, and the assembled row-bound transfer.
-/

set_option linter.style.longLine false

#check @RicciFlow.Bamler.Structure.radialWindowDefectContinuity
#print axioms RicciFlow.Bamler.Structure.radialWindowDefectContinuity
#check @RicciFlow.Bamler.Structure.radialRowIntegrandIntegrable
#print axioms RicciFlow.Bamler.Structure.radialRowIntegrandIntegrable
#check @RicciFlow.Bamler.Structure.radialWindowDefectLimit_of_children
#print axioms RicciFlow.Bamler.Structure.radialWindowDefectLimit_of_children
#check @RicciFlow.Bamler.Structure.radialWindowTransfer_of_chartConvergence
#print axioms RicciFlow.Bamler.Structure.radialWindowTransfer_of_chartConvergence
