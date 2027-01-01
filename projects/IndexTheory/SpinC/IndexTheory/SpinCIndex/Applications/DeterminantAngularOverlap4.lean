import IndexTheory.SpinCIndex.Applications.ComplexAngularCovector
import IndexTheory.Index.SpinCBundleConnection4

/-! Actual overlap compatibility of the local negative angular-plus-connection
covector on the original determinant line. This does not yet construct a
smooth global total-space differential form or a relative Thom cochain. -/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex.DeterminantAngularOverlap4
open IndexTheory.Index.Spin4 ComplexAngularCovector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

/-- The local covector uses the SAME determinant connection coefficients. -/
def localAngularCovector (i : ι) (x : M) (z : ℂ) :
    (TangentSpace I x × ℂ) →L[ℝ] ℝ :=
  (angularCovector z).comp (ContinuousLinearMap.snd ℝ (TangentSpace I x) ℂ) +
    (-1 / (2 * Real.pi)) •
      (Complex.imCLM.comp (A.determinantForm i x)).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace I x) ℂ)

theorem localAngularCovector_apply (i : ι) (x : M) (z : ℂ)
    (X : TangentSpace I x) (v : ℂ) :
    localAngularCovector A i x z (X,v) =
      angularCovector z v + (-1 / (2 * Real.pi)) * (A.determinantForm i x X).im := rfl

/-- Substitute the original i-to-j determinant character and its ACTUAL
manifold derivative into the gauge cancellation identity. -/
theorem localAngularCovector_overlap (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j) {z : ℂ} (hz : z ≠ 0)
    (X : TangentSpace I x) (v : ℂ) :
    localAngularCovector A j x ((spinCDeterminant (C.transition i j x) : ℂ) * z)
      (X, mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X * z +
        (spinCDeterminant (C.transition i j x) : ℂ) * v) =
      localAngularCovector A i x z (X,v) := by
  rw [localAngularCovector_apply, localAngularCovector_apply,
    A.determinant_overlap i j x hx X]
  exact angularCovector_connection_gauge (Circle.coe_ne_zero _) hz _ _ _

end IndexTheory.SpinCIndex.DeterminantAngularOverlap4
