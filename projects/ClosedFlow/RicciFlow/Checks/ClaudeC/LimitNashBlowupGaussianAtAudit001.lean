/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitNashBlowupGaussianAt

/-! # Audit: the blow-up step at a regular limit point over the smooth chart child

Axiom closure of `limitNashBlowupGaussianAt_of_child` and of its transfer lemmas. The child
`ChartKernelGaussianAsymptoticsStatement` is a hypothesis of the theorem, not an axiom.
-/

open RicciFlow.Bamler.Structure

#print axioms limitNashBlowupGaussianAt_of_child
#print axioms chart_blowup_transfer
#print axioms chart_kernel_concentration
#print axioms restrict_image_eq_map_restrict_comap
