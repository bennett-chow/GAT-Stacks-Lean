import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Instances.Matrix

/-! # The continuous linear map of bilinear coefficients in a finite frame -/
set_option autoImplicit false
noncomputable section
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Evaluate an actual bilinear form in a fixed finite family of vectors. -/
def bilinearComponentMap (b : ι → E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix ι ι ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i))

omit [Fintype ι] in
@[simp] theorem bilinearComponentMap_apply (b : ι → E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (i j : ι) :
    bilinearComponentMap b B i j = B (b i) (b j) := rfl

end IndexTheory
