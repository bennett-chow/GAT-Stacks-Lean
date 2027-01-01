import IndexTheory.Index.PhaseEquationKernelOrder
import IndexTheory.Index.PhaseFiberTransitionDerivative
import Mathlib.Tactic.Linter

/-! Actual tangent coordinates into the joined equation's phase kernel.
The original phase chart and the orientation construction are joined by the
explicit target permutation, with no change of ambient tangent vector. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.PhaseFiberTangentCoordinates
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet PhaseFiberTransition RegularPhaseSlice

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem equation_contDiff (f : P × E → F) (g : P × E → Z)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E) (ℓ : E →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (PhaseFiberTransition.phaseEquation f g u ℓ) := by
  have hp : ContDiff ℝ ∞ (fun x : P × E => (ℓ (u+x.2)).im) :=
    Complex.imCLM.contDiff.comp
      ((ℓ.restrictScalars ℝ).contDiff.comp (contDiff_const.add contDiff_snd))
  exact (hf.prodMk hp).prodMk hg

variable (f : P × E → F) (g : P × E → Z)
  (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : E) (ℓ : E →L[ℂ] ℂ)
  {D : (P × E) →L[ℝ] ((F × ℝ) × Z)}
  {R : ((F × ℝ) × Z) →L[ℝ] P × E}
  {hR : D.comp R = ContinuousLinearMap.id ℝ ((F × ℝ) × Z)}
  (e : OpenPartialHomeomorph (P × E) (D.ker × ((F × ℝ) × Z)))
  (he : (e : (P × E) → D.ker × ((F × ℝ) × Z)) =
    coordinateMap D R hR (PhaseFiberTransition.phaseEquation f g u ℓ))
  (hei : ContDiffOn ℝ ∞ e.symm e.target) (η : Z)
  {v : D.ker} (hv : v ∈ parameterDomain e ((0,0),η))

def tangentCoordinates : D.ker ≃L[ℝ]
    ((fderiv ℝ (PhaseEquationKernelOrder.joined f g η)
      (parametrization e ((0,0),η) v)).prod (phaseFunctional ℓ)).ker :=
  (SplitSubmersionLevelSet.tangentEquiv e he
      (equation_contDiff f g hf hg u ℓ).contDiffOn hei ((0,0),η) hv).trans
    (PhaseEquationKernelOrder.kernelEquiv f g u ℓ η
      (hf.differentiable (by simp) _) (hg.differentiable (by simp) _))

theorem tangentCoordinates_coe (w : D.ker) :
    (tangentCoordinates f g hf hg u ℓ e he hei η hv w).val =
      fderiv ℝ (parametrization e ((0,0),η)) v w := rfl

end IndexTheory.Index.PhaseFiberTangentCoordinates
#lint- only unusedArguments simpNF checkType synTaut
