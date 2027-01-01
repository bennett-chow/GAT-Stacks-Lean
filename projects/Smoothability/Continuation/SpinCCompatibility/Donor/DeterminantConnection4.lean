import Continuation.SpinCCompatibility.Donor.NativeConnection4

/-! Literal donor connection on the actual determinant line. -/

namespace IndexTheory.Index.Spin4.SpinCConnectionForms4
noncomputable section
open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

/-- The connection operator on the weight-two determinant line is scalar
multiplication by the supplied determinant connection one-form. -/
def determinantOperatorForm (i : ι) (x : M) :
    TangentSpace I x →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).comp (A.determinantForm i x)

private instance determinantRealFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantRealFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantRealCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

private instance determinantFiberTopologicalAddGroup :
    ∀ x, IsTopologicalAddGroup (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (IsTopologicalAddGroup ℂ)

private instance determinantFiberContinuousSMul :
    ∀ x, ContinuousSMul ℝ (C.determinantCore.Fiber x) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ ℂ)

/-- The actual connection on the determinant line of the same cocycle. -/
def determinantCovariantDerivative : CovariantDerivative I ℂ C.determinantCore.Fiber :=
  coreChartCovariantDerivative C.determinantRealCore A.determinantOperatorForm


end
end IndexTheory.Index.Spin4.SpinCConnectionForms4
