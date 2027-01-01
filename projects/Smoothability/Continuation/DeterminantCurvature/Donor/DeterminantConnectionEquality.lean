import Continuation.SpinCCompatibility.Donor.DeterminantConnection4

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

noncomputable section
open Bundle Set ContinuousLinearMap
open IndexTheory.Index IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProConnectionEqualityConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- Active determinant coefficients identify the original global line connection. -/
theorem determinantCovariantDerivative_eq_of_coefficients
    (A B : SpinCConnectionForms4 C)
    (hD : ∀ i, ∀ x ∈ C.baseSet i, A.determinantForm i x = B.determinantForm i x) :
    A.determinantCovariantDerivative = B.determinantCovariantDerivative := by
  ext s x X
  simp only [SpinCConnectionForms4.determinantCovariantDerivative,
    coreChartCovariantDerivative]
  change _ + A.determinantOperatorForm (C.indexAt x) x X (s x) =
    _ + B.determinantOperatorForm (C.indexAt x) x X (s x)
  have hp : A.determinantOperatorForm (C.indexAt x) x =
      B.determinantOperatorForm (C.indexAt x) x := by
    simp only [SpinCConnectionForms4.determinantOperatorForm, hD _ _ (C.mem_baseSet_at x)]
  rw [hp]

end IndexTheory.SpinCIndex.ProConnectionEqualityConsumer
end
