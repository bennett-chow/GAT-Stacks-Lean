import RicciFlow.Bamler.Structure.Box218RowSliceMeasureDensityProof

/-! J498 axiom check: (F-m-ρ) `Box218RowSliceMeasureDensityStatement`, (Wb-1)
`Box218RowDensityMeasureStatement`, the reproduction-density lemma, and (F-m) over (F-m-D). -/

open RicciFlow.Bamler.Structure

#print axioms box218Row_probability_eq_withDensity
#print axioms box218RowDensityMeasure
#print axioms box218RowSliceMeasureDensity

/-- (F-m) now rests on (F-m-D) alone. -/
example (hD : Box218RowSolitonDefectJointMeasurableStatement) :
    Box218RowSliceDefectMeasurableStatement :=
  box218RowSliceDefectMeasurable_of_densityChildren box218RowSliceMeasureDensity hD
