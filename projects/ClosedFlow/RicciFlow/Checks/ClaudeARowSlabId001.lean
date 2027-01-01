/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseRowSlabIdentificationProof

/-! Axiom audit (Claude A): K1 child (b), the row identification of the base slab
(`CentredBaseRowSlabIdentificationProof.lean`). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.LimitRow.mem_slabConjugate_support
#print axioms RicciFlow.Bamler.Structure.preTime_one_half
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.slabMF
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.slabSP
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.slabSP_support_eq_univ
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.toM
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.supVal
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.supVal_measurableEmbedding
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.supVal_map_kernel
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.supVal_map_probability
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.supVal_symm
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.toM_inclusion
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.midIso
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.toM_midIso
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pairP
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pairQ
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pVal
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pVal_measurableEmbedding
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pVal_map_kernel
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.pVal_map_probability
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal_measurableEmbedding
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal_mk
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal_map_kernel
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal_map_probability
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.sliceIso
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.sliceIso_apply
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.qVal_sliceIso
#print axioms RicciFlow.Bamler.Structure.RowSlabShift.isAEIsometricOn_repointed_shift
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.limitRow_shiftStart_eq
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.baseRow_shiftStart_eq
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.pole_base_conjugateKernelMeasure_eq
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.shift_conjugateKernelMeasure_eq
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.shiftMetric_eq
#print axioms RicciFlow.Bamler.Structure.centredBaseRowSlabIdentification
