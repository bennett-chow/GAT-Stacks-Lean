import IndexTheory.Index.CurvatureContinuousStableReference
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvatureGivenReferenceFamily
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
      LocalStableReferenceFamily.Package
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
        (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
        U ⟨x₀,hn,hz⟩ := by
  let : CompleteSpace E := hE
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨hg,hreal,S₀,hS₀⟩ := hpoint x₀ hn hz
  have hd : Continuous (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val) :=
    CurvatureContinuousStableReference.continuous_complex_on_regular G D u hg (fun x hn hz => (hpoint x hn hz).2.1)
  have hform (p : P) (v : E) :
      (fderiv ℝ G x₀) (p,v) = D x₀ v + CurvatureCoefficient.coefficient G x₀ p := by
    have hv : (fderiv ℝ G x₀) (0,v) = D x₀ v :=
      congrArg (fun T : E →L[ℝ] F => T v) hreal
    rw [show (p,v) = (0,v)+(p,0) by simp, map_add,hv]
    rfl
  have hfull : ContDiff ℝ ∞ G ∧ ∃ V : P × E →L[ℝ] F,
      (∀ p v, V (p,v) = D x₀ v + CurvatureCoefficient.coefficient G x₀ p) ∧
      True ∧ True ∧ Function.Surjective V ∧ HasFDerivAt G V x₀ ∧
      ∃ S : F →L[ℝ] P × E, V.comp S = ContinuousLinearMap.id ℝ F :=
    ⟨hg,fderiv ℝ G x₀,hform,trivial,trivial,
      fun y => ⟨S₀ y,congrArg (fun A : F →L[ℝ] F => A y) hS₀⟩,
      (hg.differentiable (by simp)).differentiableAt.hasFDerivAt,S₀,hS₀⟩
  let : FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (D x₀)).ker :=
    FiniteComplexStabilizer.finiteDimensional_referenceKernel U (D x₀) (hD x₀)
  obtain ⟨B,hB,_,_,_,R,hR,_,_,_⟩ :=
    CurvatureStableReference.of_given_reference G f₂ x₀ (D x₀) (hD x₀)
      (CurvatureCoefficient.coefficient G x₀) (fun _ => True) (fun _ => True) hfull
      L (hsecond x₀) T3 hr hl W honto U S hS
  have he : B = CurvatureCoefficient.coefficient G x₀ := by ext p; exact hB p
  subst B
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  exact LocalStableReferenceFamily.exists_package
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => D x.val)
    (fun x : {x : P × E | u+x.2≠0 ∧ G x=0} => CurvatureCoefficient.coupling G T3 W x.val)
    hd ((CurvatureCoefficient.continuous_coupling G hg T3 W).comp continuous_subtype_val)
    U ⟨x₀,hn,hz⟩ R S hR hS
end IndexTheory.Index.CurvatureGivenReferenceFamily
#lint- only unusedArguments simpNF synTaut
