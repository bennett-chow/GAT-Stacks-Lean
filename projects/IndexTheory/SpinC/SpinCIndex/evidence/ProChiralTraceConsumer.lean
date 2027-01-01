import IndexTheory.Index.SpinCBundleCore4
import IndexTheory.SpinCIndex.GradedTraceDecomposition

/-! Exact original-fiber comparison between the four-spinor complex supertrace
and the two actual chiral complex traces. No heat or curvature formula is assumed. -/

noncomputable section
open IndexTheory.Index.Spin4

namespace IndexTheory.SpinCIndex.ProChiralTraceConsumer

/-- The original chirality is the difference of its original chiral projections. -/
theorem originalChirality_split :
    fiberChirality = positiveSpinors.subtype.comp
      (positiveSpinorEquiv.toLinearMap.comp positiveProjection) -
      negativeSpinors.subtype.comp (negativeSpinorEquiv.toLinearMap.comp negativeProjection) := by
  ext ψ i
  change (fiberChirality ψ) i =
    (positiveEmbedding (positiveProjection ψ)) i - (negativeEmbedding (negativeProjection ψ)) i
  fin_cases i <;> simp [fiberChirality_apply, positiveEmbedding_apply, positiveProjection_apply,
    negativeEmbedding_apply, negativeProjection_apply]

/-- The same original endomorphism has the expected difference of complex chiral traces. -/
theorem originalFiberSupertrace_chiral (T : Module.End ℂ SpinorFiber) :
    IndexTheory.Index.Spin4.fiberSupertrace T =
      LinearMap.trace ℂ positiveSpinors
        ((positiveSpinorEquiv.toLinearMap.comp positiveProjection).comp
          (T.comp positiveSpinors.subtype)) -
      LinearMap.trace ℂ negativeSpinors
        ((negativeSpinorEquiv.toLinearMap.comp negativeProjection).comp
          (T.comp negativeSpinors.subtype)) :=
  trace_chirality_mul_of_split positiveSpinors.subtype
    (positiveSpinorEquiv.toLinearMap.comp positiveProjection) negativeSpinors.subtype
    (negativeSpinorEquiv.toLinearMap.comp negativeProjection) fiberChirality T
    originalChirality_split

/-- The published matrix-to-chiral operators preserve exactly this trace comparison. -/
theorem originalMatrixSupertrace_chiral (A : SpinMatrix) :
    supertrace A =
      LinearMap.trace ℂ positiveSpinors (positiveActionMatrixCLM A).toLinearMap -
      LinearMap.trace ℂ negativeSpinors (negativeActionMatrixCLM A).toLinearMap := by
  rw [← fiberSupertrace_matrix]
  exact originalFiberSupertrace_chiral A.toEuclideanLin

#check @originalChirality_split
#print axioms originalChirality_split
#check @originalFiberSupertrace_chiral
#print axioms originalFiberSupertrace_chiral
#check @originalMatrixSupertrace_chiral
#print axioms originalMatrixSupertrace_chiral

end IndexTheory.SpinCIndex.ProChiralTraceConsumer
