import IndexTheory.Index.JoinedCurvatureKernelFamily
import IndexTheory.Index.PhaseEquationKernelOrder
import Mathlib.Tactic.Linter

/-! Identify the actual endpoint of the joined homotopy with the augmented
original equation derivative. Every ambient tangent vector and W are retained. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.JoinedEndpointKernel
open PhaseEquationKernelOrder
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def stabilizer (W : Submodule ℝ Z) : W →L[ℝ] F × Z :=
  (0 : W →L[ℝ] F).prod W.subtypeL

theorem ambient_one (f₁ f₂ : P × E → Z) (x : P × E) :
    JoinedCurvatureKernelFamily.ambient f₁ f₂ x 1 = fderiv ℝ f₁ x := by
  simp only [JoinedCurvatureKernelFamily.ambient,one_smul]
  abel

theorem family_one (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E) :
    JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,1) =
      ((fderiv ℝ G x).prod (fderiv ℝ f₁ x)).coprod (stabilizer (F := F) W) := by
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ G x v.1,
    JoinedCurvatureKernelFamily.ambient f₁ f₂ x 1 v.1 + (v.2 : Z)) = _
  rw [ambient_one]
  change (_,_) = (fderiv ℝ G x v.1 + 0, fderiv ℝ f₁ x v.1 + (v.2 : Z))
  rw [add_zero]

theorem recentered_family_one (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (η : Z) {x : P × E}
    (hG : DifferentiableAt ℝ G x) (h₁ : DifferentiableAt ℝ f₁ x) :
    JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,1) =
      (fderiv ℝ (joined G f₁ η) x).coprod (stabilizer (F := F) W) := by
  rw [fderiv_joined G f₁ η hG h₁, family_one]

/-- The endpoint identification retains the same actual augmented tangent
vector, including its original W component. -/
def endpointEquiv (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E) :
    (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,1)).ker ≃L[ℝ]
      (((fderiv ℝ G x).prod (fderiv ℝ f₁ x)).coprod (stabilizer (F := F) W)).ker :=
  (LinearIsometryEquiv.ofEq _ _ (congrArg (fun L : (P × E) × W →L[ℝ] F × Z => L.ker)
    (family_one G f₁ f₂ W x))).toContinuousLinearEquiv

theorem endpointEquiv_coe (G : P × E → F) (f₁ f₂ : P × E → Z)
    (W : Submodule ℝ Z) (x : P × E)
    (v : (JoinedCurvatureKernelFamily.family G f₁ f₂ W (x,1)).ker) :
    (endpointEquiv G f₁ f₂ W x v).val = v.val := rfl

end IndexTheory.Index.JoinedEndpointKernel
#lint- only unusedArguments simpNF checkType synTaut
