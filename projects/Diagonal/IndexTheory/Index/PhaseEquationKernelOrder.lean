import IndexTheory.Index.PhysicalNormalizationKernelTransport
import IndexTheory.Index.PhaseFiberTransition
import Mathlib.Tactic.Linter

/-! Explicitly reconcile the original chart equation order ((f,phase),g)
with the joined-equation orientation order ((f,g),phase). The ambient tangent
vector is unchanged by the resulting kernel equivalence. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhaseEquationKernelOrder
open RegularPhaseSlice

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def reorder : ((F × ℝ) × Z) ≃L[ℝ] ((F × Z) × ℝ) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem reorder_apply (x : (F × ℝ) × Z) :
    reorder x = ((x.1.1,x.2),x.1.2) := rfl

/-- Recenter only the target value of the same curvature equation. -/
def joined (f : P × E → F) (g : P × E → Z) (η : Z) (x : P × E) : F × Z :=
  (f x,g x-η)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem fderiv_joined (f : P × E → F) (g : P × E → Z) (η : Z) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (joined f g η) x = (fderiv ℝ f x).prod (fderiv ℝ g x) :=
  (hf.hasFDerivAt.prodMk (hg.hasFDerivAt.sub_const η)).fderiv

theorem fderiv_chart_equation (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (PhaseFiberTransition.phaseEquation f g u ℓ) x =
      ((fderiv ℝ f x).prod (phaseFunctional ℓ)).prod (fderiv ℝ g x) := by
  have hp : HasFDerivAt (fun y : P × E => (ℓ (u+y.2)).im) (phaseFunctional ℓ) x := by
    have he : (fun y : P × E => (ℓ (u+y.2)).im) =
        fun y => (ℓ u).im + phaseFunctional ℓ y := by
      funext y
      simp only [map_add, Complex.add_im, phaseFunctional_apply]
    rw [he]
    exact (phaseFunctional (A := P) ℓ).hasFDerivAt.const_add _
  exact ((hf.hasFDerivAt.prodMk hp).prodMk hg.hasFDerivAt).fderiv

theorem derivative_intertwines (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) (η : Z) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : P × E) :
    ((fderiv ℝ (joined f g η) x).prod (phaseFunctional ℓ)) v =
      reorder (fderiv ℝ (PhaseFiberTransition.phaseEquation f g u ℓ) x v) := by
  rw [fderiv_joined f g η hf hg, fderiv_chart_equation f g u ℓ hf hg]
  rfl

/-- Same actual tangent vector, with an explicit bounded target permutation.
No dimension equality or identification of abstract carriers is substituted. -/
def kernelEquiv (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) (η : Z) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    (fderiv ℝ (PhaseFiberTransition.phaseEquation f g u ℓ) x).ker ≃L[ℝ]
      ((fderiv ℝ (joined f g η) x).prod (phaseFunctional ℓ)).ker :=
  RegularKernelOrientationTransport.kernelEquiv _ _
    (ContinuousLinearEquiv.refl ℝ (P × E)) reorder
    (derivative_intertwines f g u ℓ η hf hg)

theorem kernelEquiv_coe (f : P × E → F) (g : P × E → Z)
    (u : E) (ℓ : E →L[ℂ] ℂ) (η : Z) {x : P × E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (v : (fderiv ℝ (PhaseFiberTransition.phaseEquation f g u ℓ) x).ker) :
    (kernelEquiv f g u ℓ η hf hg v).val = v.val := rfl

end IndexTheory.Index.PhaseEquationKernelOrder
#lint- only unusedArguments simpNF checkType synTaut
