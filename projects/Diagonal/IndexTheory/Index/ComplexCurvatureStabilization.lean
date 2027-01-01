import IndexTheory.Index.CurvatureStabilizationKernel
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexCurvatureStabilization
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The real spinor slice of the actual universal derivative is the scalar
restriction of the same genuine complex Dirac operator, as a bounded map. -/
theorem real_slice (D : E →L[ℂ] F) (U : P × E →L[ℝ] F) (b : P → F)
    (hformula : ∀ p v, U (p,v) = D v + b p) :
    U.comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ := by
  have hb : b 0 = 0 := by
    have hz := hformula 0 0
    change U 0 = D 0 + b 0 at hz
    simpa only [map_zero, zero_add] using hz.symm
  ext v
  change U (0,v) = D v
  simpa only [hb,add_zero] using hformula 0 v

/-- The original affine curvature stabilization is identified with a real
augmentation of the SAME complex Dirac operator. The two scalar structures
are the actual restricted structures in the input; there is no independent
real model operator or complex structure on the real stabilizer W. -/
theorem of_full_split
    (G : P × E → F) (f₂ : P × E → Z) (x : P × E)
    (D : E →L[ℂ] F) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + b p) ∧ Q U ∧ R U ∧ Function.Surjective U ∧
        HasFDerivAt G U x ∧ ∃ S : F →L[ℝ] P × E,
          U.comp S = ContinuousLinearMap.id ℝ F)
    (L : P →L[ℝ] Z)
    (hf : HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (T3 : Z →L[ℝ] P)
    (hright : L.comp T3 = ContinuousLinearMap.id ℝ Z)
    (hleft : T3.comp L = ContinuousLinearMap.id ℝ P) (W : Submodule ℝ Z) :
    (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ ∧
    ∃ B : P →L[ℝ] F, (∀ p, B p = b p) ∧
      (∃ e : ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL).ker
          ≃L[ℝ] ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL))).ker,
        (∀ k, (e k).val = (k.val.1.val.2,k.val.2)) ∧
        (∀ y, (e.symm y).val.1.val.1 = T3 (W.subtypeL y.val.2))) ∧
      (Function.Surjective ((LevelSetFredholmCriticalValues.restrictedDerivative G f₂ x).coprod W.subtypeL) →
        Function.Surjective ((D.restrictScalars ℝ).coprod (B.comp (T3.comp W.subtypeL)))) := by
  obtain ⟨_,U,hform,_,_,hU,hG,_,_⟩ := hs
  have hslice := real_slice D U b hform
  obtain ⟨B,hB,e,ht⟩ := CurvatureStabilizationKernel.of_derivatives
    G f₂ x U (D.restrictScalars ℝ) b hform hG L hf T3 hright hleft W.subtypeL
  refine ⟨?_,B,hB,e,ht hU⟩
  rw [hG.fderiv]
  exact hslice

end IndexTheory.Index.ComplexCurvatureStabilization
#lint- only unusedArguments simpNF synTaut
