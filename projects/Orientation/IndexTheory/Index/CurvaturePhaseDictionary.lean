import IndexTheory.Index.PhaseKernelStabilization
import IndexTheory.Index.CurvatureContinuousStableReference
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvaturePhaseDictionary
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The genuine coefficient component transforms by target phase, while
its original parameter input is fixed. -/
theorem coefficient_equivariant (G : P × E → F) (u : E)
    (hG : ContDiff ℝ ∞ G)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (z : Circle) (x : P × E) :
    CurvatureCoefficient.coefficient G (UniversalCircle4.shiftCircle u z x) =
      ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp
        (CurvatureCoefficient.coefficient G x) := by
  ext p
  have h := congrArg (fun A : P × E →L[ℝ] F => A (p,0))
    (PhaseKernelStabilization.derivative_equivariant G u hG heq z x)
  simpa [CurvatureCoefficient.coefficient,PhaseKernelStabilization.shiftLinear,
    PhaseKernelStabilization.phaseEquiv] using h

/-- Actual complex-linear spinor restrictions at two orbit-related points
force the SAME complex Dirac operator, by canceling the genuine nonzero phase. -/
theorem dirac_invariant (G : P × E → F) (u : E)
    (hG : ContDiff ℝ ∞ G)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (z : Circle) (x : P × E) (D₀ D₁ : E →L[ℂ] F)
    (h₀ : (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D₀.restrictScalars ℝ)
    (h₁ : (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).comp
      (ContinuousLinearMap.inr ℝ P E) = D₁.restrictScalars ℝ) : D₁ = D₀ := by
  ext v
  have hh := congrArg (fun A : P × E →L[ℝ] F => A (0,v))
    (PhaseKernelStabilization.derivative_equivariant G u hG heq z x)
  have hx : (fderiv ℝ G x) (0,v) = D₀ v := congrArg (fun A : E →L[ℝ] F => A v) h₀
  have hy : (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)) (0,(z : ℂ) • v) =
      D₁ ((z : ℂ) • v) := congrArg (fun A : E →L[ℝ] F => A ((z : ℂ) • v)) h₁
  change (fderiv ℝ G (UniversalCircle4.shiftCircle u z x))
    (0,(z : ℂ) • v) = (z : ℂ) • (fderiv ℝ G x) (0,v) at hh
  rw [hx,hy,map_smul] at hh
  exact (PhaseKernelStabilization.phaseEquiv (E := F) z).injective hh

/-- The SAME original real stabilizer has a phase-equivariant coupling;
no complex structure or Circle action is imposed on W. -/
theorem coupling_equivariant (G : P × E → F) (u : E)
    (hG : ContDiff ℝ ∞ G)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z) (z : Circle) (x : P × E) :
    CurvatureCoefficient.coupling G T3 W (UniversalCircle4.shiftCircle u z x) =
      ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp
        (CurvatureCoefficient.coupling G T3 W x) := by
  unfold CurvatureCoefficient.coupling
  rw [coefficient_equivariant G u hG heq]
  rfl

/-- Transparent actual regular-locus phase dictionary. -/
def Package (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
  letI := a
  ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
    D (z • x).val = D x.val ∧
    CurvatureCoefficient.coefficient G (z • x).val =
      ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp
        (CurvatureCoefficient.coefficient G x.val) ∧
    ∀ (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z),
      CurvatureCoefficient.coupling G T3 W (z • x).val =
        ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp
          (CurvatureCoefficient.coupling G T3 W x.val)

theorem on_regular (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (hpoint : ∀ x : P × E, u+x.2≠0 → G x=0 →
      ContDiff ℝ ∞ G ∧
      (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = (D x).restrictScalars ℝ ∧
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (heq : ∀ (z : Circle) x, G (UniversalCircle4.shiftCircle u z x) = (z : ℂ) • G x)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (ha : ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
      (@SMul.smul _ _ a.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val) :
    Package (Z := Z) G D u a := by
  let := a
  intro z x
  have hshift : (z • x).val = UniversalCircle4.shiftCircle u z x.val := ha z x
  have hx := hpoint x.val x.property.1 x.property.2
  have hy := hpoint (z • x).val (z • x).property.1 (z • x).property.2
  have hh : (fderiv ℝ G (UniversalCircle4.shiftCircle u z x.val)).comp
      (ContinuousLinearMap.inr ℝ P E) = (D (z • x).val).restrictScalars ℝ := by
    rw [← hshift]
    exact hy.2.1
  refine ⟨dirac_invariant G u hx.1 heq z x.val _ _ hx.2.1 hh,?_,?_⟩
  · rw [hshift]
    exact coefficient_equivariant G u hx.1 heq z x.val
  intro T3 W
  rw [hshift]
  exact coupling_equivariant G u hx.1 heq T3 W z x.val
end IndexTheory.Index.CurvaturePhaseDictionary
#lint- only unusedArguments simpNF synTaut
