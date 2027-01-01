import IndexTheory.Index.CurvatureGivenReferenceFamily
import IndexTheory.Index.LocalKernelOrientation
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureKernelOrientation
open Set Topology
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Genuine local continuous stable comparison at each actual regular SW
point. The same original real W is retained, the supplied complex reference is retained and
both continuous local inverse families are produced, and the coefficient
family is the specified derivative component. T3 and W-surjectivity remain
honest inputs. -/
theorem of_pointwise_data
    (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (f₂ : P × E → Z) (L : P →L[ℝ] Z)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ x, (D x).IsFredholm) (hE : CompleteSpace E)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L = ContinuousLinearMap.id ℝ P)
    (W : Submodule ℝ Z) [FiniteDimensional ℝ W]
    (x₀ : P × E) (hn : u+x₀.2≠0) (hz : G x₀=0)
    (honto : Function.Surjective
      ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x₀).coprod W.subtypeL))
    (U : Submodule ℂ F) [FiniteDimensional ℂ U]
    (S : F →L[ℂ] E × U)
    (hS : (FiniteComplexStabilizer.complexAugmented U (D x₀)).comp S = ContinuousLinearMap.id ℂ F) :
      LocalKernelOrientation.Package
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
        U ⟨x₀,hn,hz⟩ := by
  let : CompleteSpace E := hE
  have hg := (hpoint x₀ hn hz).1
  have hd := CurvatureContinuousStableReference.continuous_complex_on_regular G D u hg
    (fun x hn hz => (hpoint x hn hz).2.1)
  have hc : Continuous (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} =>
      CurvatureCoefficient.coupling G T3 W x.val) :=
    (CurvatureCoefficient.continuous_coupling G hg T3 W).comp continuous_subtype_val
  exact LocalKernelOrientation.of_package
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
    U ⟨x₀,hn,hz⟩ hd hc (hD x₀)
    (CurvatureGivenReferenceFamily.of_pointwise_data G D u f₂ L hpoint hD hE hsecond
      T3 hr hl W x₀ hn hz honto U S hS)
end IndexTheory.Index.CurvatureKernelOrientation
#lint- only unusedArguments simpNF synTaut
