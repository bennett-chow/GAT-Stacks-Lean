import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice

/-! # Axiom audit for the row-maximal static slice closed over its children

Prints the axiom closures of `rowMaximalStaticSlice_of_children`, of the proved
mass-one and row-maximality step, and of the generic compact-test lower mass bound.
-/

#print axioms RicciFlow.Bamler.Structure.rowMaximalStaticSlice_of_children
#print axioms RicciFlow.Bamler.Structure.RowSlicePresentation.isRowMaximal_toSplitStaticLimit
#print axioms RicciFlow.Bamler.Structure.one_le_measure_univ_of_tendsto_compact_tests
#print axioms RicciFlow.Bamler.Structure.SplitStaticRows.slice_mem_slab
