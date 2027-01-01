import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace IndexTheory.SpinCIndex.ProCanonicalModelBasisConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)

/-- Reindex dimension four without rotating or replacing the given model axes. -/
def originalModelIndex : Fin 4 ≃ Fin (Module.finrank ℝ Model4) :=
  finCongr (by simp [Model4])

/-- The actual coordinate orthonormal basis, reindexed only for finrank APIs.
Mathlib's abstract `stdOrthonormalBasis` is not assumed to be these axes. -/
def originalModelBasis : OrthonormalBasis (Fin (Module.finrank ℝ Model4)) ℝ Model4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).reindex originalModelIndex

/-- Exact agreement with the original Clifford-coordinate axes. -/
theorem originalModelBasis_apply (a : Fin 4) :
    originalModelBasis (originalModelIndex a) = EuclideanSpace.single a (1 : ℝ) := by
  simp only [originalModelBasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_apply_apply, EuclideanSpace.basisFun_apply]

#check @originalModelIndex
#print originalModelIndex
#print axioms originalModelIndex
#check @originalModelBasis
#print originalModelBasis
#print axioms originalModelBasis
#check @originalModelBasis_apply
#print axioms originalModelBasis_apply
end IndexTheory.SpinCIndex.ProCanonicalModelBasisConsumer
