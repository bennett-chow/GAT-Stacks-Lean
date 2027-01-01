import SpinCIndex.evidence.ProGradedConnectionConsumer
import SpinCIndex.evidence.ProGradedCoefficientConsumer
import IndexTheory.SpinCIndex.ComplexChiralAlgebra

/-! The product algebra retains BOTH original chiral operator carriers.
Its block map uses the SAME original split and Gamma; its trace is the SAME
original complex supertrace. The intermediate product norm is not asserted
to be the original full-spinor Hermitian norm. No global bundle is replaced. -/

noncomputable section
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProGradedConnectionConsumer
open IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
namespace IndexTheory.SpinCIndex.ProChiralAlgebraConsumer

/-- The pair of the original chiral endomorphism algebras. -/
abbrev OriginalChiralEndPair :=
  (positiveSpinors →L[ℂ] positiveSpinors) × (negativeSpinors →L[ℂ] negativeSpinors)

private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup OriginalFiberEnd :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalFiberEnd
    (inferInstance : NonUnitalNormedRing OriginalFiberEnd)
private local instance : NormedSpace ℝ OriginalFiberEnd :=
  NormedAlgebra.toNormedSpace OriginalFiberEnd

/-- The block map lands in the original full-spinor norm, through its actual split. -/
def originalChiralAlgebraBlock : OriginalChiralEndPair →L[ℝ] OriginalFiberEnd :=
  complexChiralBlock originalChiralSplit.toContinuousLinearEquiv

/-- Its underlying operator is exactly the previously checked original block. -/
theorem originalChiralAlgebraBlock_toLinearMap (A : OriginalChiralEndPair) :
    (originalChiralAlgebraBlock A).toLinearMap =
      originalChiralBlockEnd A.1.toLinearMap A.2.toLinearMap := rfl

/-- The pair identity is the SAME original full-spinor identity. -/
theorem originalChiralAlgebraBlock_one : originalChiralAlgebraBlock 1 = 1 :=
  complexChiralBlock_one _

/-- Original operator composition is preserved in its original order. -/
theorem originalChiralAlgebraBlock_mul (A B : OriginalChiralEndPair) :
    originalChiralAlgebraBlock (A * B) =
      originalChiralAlgebraBlock A * originalChiralAlgebraBlock B :=
  complexChiralBlock_mul _ A B

/-- The SAME original Gamma commutes with every assembled chiral pair. -/
theorem originalChiralAlgebraBlock_chirality (A : OriginalChiralEndPair) :
    Commute fiberChirality (originalChiralAlgebraBlock A).toLinearMap :=
  originalChiralBlockEnd_chirality _ _

/-- The pair trace is exactly the original complex supertrace on its block. -/
theorem originalChiralPairTrace_eq_full (A : OriginalChiralEndPair) :
    chiralRealTrace A = originalFiberRealSupertrace (originalChiralAlgebraBlock A) := by
  rw [originalFiberRealSupertrace_apply, originalChiralAlgebraBlock_toLinearMap,
    originalChiralBlockEnd_supertrace, chiralRealTrace_apply]

/-- The actual original complex ranks are both two. -/
theorem originalChiralPairTrace_one : chiralRealTrace (1 : OriginalChiralEndPair) = 0 :=
  chiralRealTrace_one (finrank_positiveSpinors.trans finrank_negativeSpinors.symm)

/-- The published matrix-to-chiral maps retain the same complex supertrace. -/
theorem originalChiralPairTrace_matrix (A : SpinMatrix) :
    chiralRealTrace (positiveActionMatrixCLM A, negativeActionMatrixCLM A) = (supertrace A).re := by
  rw [chiralRealTrace_apply, ProChiralTraceConsumer.originalMatrixSupertrace_chiral]

/-- The actual infinitesimal spin-c action is trace-free in the pair algebra. -/
theorem originalChiralPairTrace_spinCMatrix (u : SpinCCoefficients) :
    chiralRealTrace (positiveActionMatrixCLM (spinCMatrix u),
      negativeActionMatrixCLM (spinCMatrix u)) = 0 := by
  rw [originalChiralPairTrace_matrix]
  simp [spinCMatrix, spinLift]

/-- The same original determinant half-curvature potential has zero pair trace. -/
theorem originalChiralPairTrace_diracPotential (s : ℝ) (F : Fin 6 → ℂ) :
    chiralRealTrace (positiveActionMatrixCLM (diracPotential s F),
      negativeActionMatrixCLM (diracPotential s F)) = 0 := by
  rw [originalChiralPairTrace_matrix, supertrace_diracPotential, Complex.zero_re]

#check @OriginalChiralEndPair
#print axioms OriginalChiralEndPair
#check @originalChiralAlgebraBlock
#print axioms originalChiralAlgebraBlock
#check @originalChiralAlgebraBlock_toLinearMap
#print axioms originalChiralAlgebraBlock_toLinearMap
#check @originalChiralAlgebraBlock_one
#print axioms originalChiralAlgebraBlock_one
#check @originalChiralAlgebraBlock_mul
#print axioms originalChiralAlgebraBlock_mul
#check @originalChiralAlgebraBlock_chirality
#print axioms originalChiralAlgebraBlock_chirality
#check @originalChiralPairTrace_eq_full
#print axioms originalChiralPairTrace_eq_full
#check @originalChiralPairTrace_one
#print axioms originalChiralPairTrace_one
#check @originalChiralPairTrace_matrix
#print axioms originalChiralPairTrace_matrix
#check @originalChiralPairTrace_spinCMatrix
#print axioms originalChiralPairTrace_spinCMatrix
#check @originalChiralPairTrace_diracPotential
#print axioms originalChiralPairTrace_diracPotential

end IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
