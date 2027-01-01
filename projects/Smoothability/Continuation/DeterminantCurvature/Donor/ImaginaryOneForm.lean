import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Linarith

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

noncomputable section
namespace IndexTheory.Index.Spin4
open Bundle Set
open scoped Manifold ContDiff Topology

section Imaginary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The imaginary determinant perturbation associated to a genuine global
real covector field, on the SAME tangent fibers. -/
def imaginaryOneForm (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) :
    ∀ x : M, TangentSpace I x →L[ℝ] ℂ :=
  fun x => (Complex.I : ℂ) • (Complex.ofRealCLM.comp (b x))

@[simp] theorem imaginaryOneForm_apply
    (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (x : M) (X : TangentSpace I x) :
    imaginaryOneForm b x X = Complex.I * (b x X : ℂ) := rfl

theorem imaginaryOneForm_imaginary (b : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) (X : TangentSpace I x) :
    star (imaginaryOneForm b x X) = -imaginaryOneForm b x X := by
  simp [imaginaryOneForm_apply]

/-- Every imaginary covector field is genuinely of the form `i b`, with b
the existing real imaginary-part map. No perturbations are discarded. -/
theorem imaginaryOneForm_imaginaryPart
    (a : ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (ha : ∀ x X, star (a x X) = -a x X) :
    imaginaryOneForm (fun x => Complex.imCLM.comp (a x)) = a := by
  funext x
  apply ContinuousLinearMap.ext
  intro X
  have hre := congrArg Complex.re (ha x X)
  have hzero : (a x X).re = 0 := by
    have h : (a x X).re = -(a x X).re := by simpa using hre
    linarith
  apply Complex.ext <;> simp [imaginaryOneForm_apply, hzero]

end Imaginary

end IndexTheory.Index.Spin4
end
