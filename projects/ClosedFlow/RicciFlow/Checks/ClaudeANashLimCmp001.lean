/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216NashLimitComparisonProof

/-! Axiom check for the limit Nash comparison (Bamler I, Thm 5.9, on the limit). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms box216NashLimitComparison
#print axioms box216NashSliceContinuity
#print axioms box216NashLimitComparison_of_children
#print axioms box216RowKernelWasserstein
#print axioms box216KernelWassersteinLiminf
#print axioms box216_kernel_primal_close
#print axioms box216_wassersteinOne_kernel_mono
#print axioms box216_row_scalar_ge
