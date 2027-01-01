import SpinCIndex.evidence.ProActualDensityConsumer
import IndexTheory.SpinCIndex.ComplexChiralAlgebra

/-! Change of ORIGINAL chiral coframes preserves the potential trace.
Only its linear supertrace needs a neighborhood match; the quadratic finite
curvature calculation still needs the actual center operator matches. -/

noncomputable section
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProActualDensityConsumer
namespace IndexTheory.SpinCIndex.ProPotentialFrameTraceConsumer

variable {P N P' N' : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
  [NormedAddCommGroup P'] [NormedSpace ℂ P'] [FiniteDimensional ℂ P']
  [NormedAddCommGroup N'] [NormedSpace ℂ N'] [FiniteDimensional ℂ N']

/-- Separate complex chiral changes of coordinates preserve the SAME complex
trace difference and its real part. No rank factor or realification occurs. -/
theorem chiralRealTrace_conj
    (ep : P ≃L[ℂ] P') (en : N ≃L[ℂ] N')
    (Kp : P →L[ℂ] P) (Kn : N →L[ℂ] N) :
    chiralRealTrace (P := P') (N := N')
      (ep.conjContinuousAlgEquiv Kp, en.conjContinuousAlgEquiv Kn) =
      chiralRealTrace (P := P) (N := N) (Kp, Kn) := by
  simp only [chiralRealTrace_apply]
  change (LinearMap.trace ℂ P' (ep.toLinearEquiv.conj Kp.toLinearMap) -
      LinearMap.trace ℂ N' (en.toLinearEquiv.conj Kn.toLinearMap)).re = _
  rw [LinearMap.trace_conj', LinearMap.trace_conj']

/-- An actual potential match in ONE original chiral coframe gives zero
linear real supertrace in EVERY chiral coframe of the same fibers. Thus a
radial neighborhood need not carry an unproved full Clifford-frame match. -/
theorem originalPotential_trace_zero_in_any_chiral_frame
    (qp0 qp : P ≃L[ℂ] positiveSpinors) (qn0 qn : N ≃L[ℂ] negativeSpinors)
    (Kp : P →L[ℂ] P) (Kn : N →L[ℂ] N) (s : ℝ) (F : Fin 6 → ℂ)
    (h : originalChiralAlgebraBlock
      (-(qp0.conjContinuousAlgEquiv Kp, qn0.conjContinuousAlgEquiv Kn)) =
      (diracPotential s F).toEuclideanLin.toContinuousLinearMap) :
    chiralRealTrace (P := positiveSpinors) (N := negativeSpinors)
      (qp.conjContinuousAlgEquiv Kp, qn.conjContinuousAlgEquiv Kn) = 0 := by
  rw [chiralRealTrace_conj]
  have h0 := originalPairPotentialTrace _ s F h
  rw [chiralRealTrace_conj] at h0
  exact h0

#check @chiralRealTrace_conj
#print axioms chiralRealTrace_conj
#check @originalPotential_trace_zero_in_any_chiral_frame
#print axioms originalPotential_trace_zero_in_any_chiral_frame
end IndexTheory.SpinCIndex.ProPotentialFrameTraceConsumer
