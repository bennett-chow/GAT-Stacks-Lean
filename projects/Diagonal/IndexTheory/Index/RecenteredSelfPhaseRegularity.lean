import IndexTheory.Index.RecenteredPhaseKernel
import IndexTheory.Index.PhaseSelfKernelDimension
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RecenteredSelfPhaseRegularity
open ReducibleEquationRecenter UniversalPhaseSplit4 RegularPhaseSlice
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Only the output coordinates are permuted; all spaces keep their original
maximum product norms and the domain remains literally unchanged. -/
def phaseReorder : ((F × ℝ) × Z) ≃L[ℝ] ((F × Z) × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ F ℝ Z).trans
    (((ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ Z)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ F Z ℝ).symm)

@[simp] theorem phaseReorder_apply (y : (F × ℝ) × Z) :
    phaseReorder y=((y.1.1,y.2),y.1.2) := rfl

/-- Equality of the actual two derivative maps up to the explicit target
permutation. This is stronger than equality of their kernels. -/
theorem derivative_reorder (G : P × E → F) (f1 : P × E → Z)
    (p : P) (u : E) (η : Z) (x : P × E)
    (hG : DifferentiableAt ℝ G (recenter p u x))
    (hf : DifferentiableAt ℝ f1 (recenter p u x)) :
    (fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))=
      phaseReorder.toContinuousLinearMap.comp
        (fderiv ℝ (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y))
          (recenter p u x)) := by
  have hphys : u+(recenter p u x).2=x.2 := by
    change u+(x.2-u)=x.2
    abel
  rw [hphys,RecenteredPhaseKernel.equation_fderiv G f1 p u η x hG hf]
  have hJ : DifferentiableAt ℝ (jointEquation G u x.2) (recenter p u x) := by
    let L := phaseFunctional (A := P) (innerSL ℂ x.2)
    have he : (fun y : P × E => (Inner.inner ℂ x.2 (u+y.2)).im)=
        fun y => (Inner.inner ℂ x.2 u).im+L y := by
      funext y
      simp only [inner_add_right,Complex.add_im]
      rfl
    have hp : HasFDerivAt (fun y : P × E => (Inner.inner ℂ x.2 (u+y.2)).im) L
        (recenter p u x) := by
      rw [he]
      exact L.hasFDerivAt.const_add _
    exact (hG.hasFDerivAt.prodMk hp).differentiableAt
  rw [hJ.fderiv_prodMk hf,RecenteredPhaseKernel.joint_fderiv G u x.2 _ hG]
  rfl

/-- Transfer the actual split surjection and its actual finite kernel from the
original physical phase to the recentered full equation. -/
theorem right_inverse_and_dimension (G : P × E → F) (f1 : P × E → Z)
    (p : P) (u : E) (η : Z) (x : P × E)
    (hG : DifferentiableAt ℝ G (recenter p u x))
    (hf : DifferentiableAt ℝ f1 (recenter p u x)) (k : ℤ)
    (H : ∃ R : ((F × ℝ) × Z) →L[ℝ] P × E,
      (fderiv ℝ (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y))
        (recenter p u x)).comp R=ContinuousLinearMap.id ℝ _ ∧
      FiniteDimensional ℝ (fderiv ℝ
        (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y)) (recenter p u x)).ker ∧
      (Module.finrank ℝ (fderiv ℝ
        (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y)) (recenter p u x)).ker : ℤ)=2*k-1) :
    let L := (fderiv ℝ (equation G f1 p u η) x).prod (phaseFunctional (innerSL ℂ x.2))
    ∃ R : ((F × Z) × ℝ) →L[ℝ] P × E,
      L.comp R=ContinuousLinearMap.id ℝ _ ∧
      FiniteDimensional ℝ L.ker ∧ (Module.finrank ℝ L.ker : ℤ)=2*k-1 := by
  obtain ⟨R,hR,hfinite,hdim⟩ := H
  refine ⟨R.comp phaseReorder.symm.toContinuousLinearMap,?_,?_,?_⟩
  · rw [derivative_reorder G f1 p u η x hG hf]
    apply ContinuousLinearMap.ext
    intro y
    change phaseReorder ((fderiv ℝ
      (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y)) (recenter p u x))
        (R (phaseReorder.symm y)))=y
    have he := congrArg (fun T : ((F × ℝ) × Z) →L[ℝ] ((F × ℝ) × Z) => T (phaseReorder.symm y)) hR
    change (fderiv ℝ (fun y => (jointEquation G u (u+(recenter p u x).2) y,f1 y))
      (recenter p u x)) (R (phaseReorder.symm y))=phaseReorder.symm y at he
    rw [he,ContinuousLinearEquiv.apply_symm_apply]
  · rw [RecenteredPhaseKernel.kernel_eq G f1 p u η x hG hf]
    exact hfinite
  · rw [RecenteredPhaseKernel.kernel_eq G f1 p u η x hG hf]
    exact hdim
end IndexTheory.Index.RecenteredSelfPhaseRegularity
#lint- only unusedArguments simpNF synTaut
