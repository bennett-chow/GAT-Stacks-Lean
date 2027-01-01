/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartKernelHarnackProof

/-! # Axiom check: the local Harnack bound for the kernel column

`centredChartKernelHarnack` proves `CentredChartKernelHarnackStatement` outright, through
Perelman's Harnack inequality along a smooth chart curve (`kernel_chart_lower_of_row`), the
reverse chart area inequality (`lintegral_le_image_of_le_pullback`) and the unit mass.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.lintegral_le_image_of_le_pullback
#print axioms RicciFlow.Bamler.Structure.exists_chart_sinSq_curve
#print axioms RicciFlow.Bamler.Structure.kernel_chart_lower_of_row
#print axioms RicciFlow.Bamler.Structure.centredChartKernelHarnack
