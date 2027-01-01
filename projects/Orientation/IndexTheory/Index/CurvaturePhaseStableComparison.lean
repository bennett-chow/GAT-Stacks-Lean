import IndexTheory.Index.CurvaturePhaseDictionary
import IndexTheory.Index.PhaseStableComparison
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CurvaturePhaseStableComparison
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual orbit stable-comparison square. Equality of the genuine Dirac
operators is retained explicitly, so the displayed common D is the SAME
operator at both actual points. Real W and complex U are both retained. -/
def Package (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0}) : Prop :=
  letI := a
  ∀ (z : Circle) (x : {x : P × E | u+x.2≠0 ∧ G x=0}),
    D (z • x).val = D x.val ∧
    ∀ (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z) (U : Submodule ℂ F)
      (R : F →L[ℝ] E × W) (S : F →L[ℂ] E × U)
      (hR : (((D x.val).restrictScalars ℝ).coprod
        (CurvatureCoefficient.coupling G T3 W x.val)).comp R = ContinuousLinearMap.id ℝ F)
      (hS : (FiniteComplexStabilizer.complexAugmented U (D x.val)).comp S = ContinuousLinearMap.id ℂ F),
      ∃ (e : (((D x.val).restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W x.val)).ker ≃L[ℝ]
          (((D x.val).restrictScalars ℝ).coprod (CurvatureCoefficient.coupling G T3 W (z • x).val)).ker)
        (R₁ : F →L[ℝ] E × W)
        (hR₁ : (((D x.val).restrictScalars ℝ).coprod
          (CurvatureCoefficient.coupling G T3 W (z • x).val)).comp R₁ = ContinuousLinearMap.id ℝ F),
        (∀ v, (e v).val = ((z : ℂ) • v.val.1,v.val.2)) ∧
        (∀ y, R₁ ((z : ℂ) • y) = ((z : ℂ) • (R y).1,(R y).2)) ∧
        ∀ v,
          StableKernelComparison.realComplexEquivalence (D x.val)
            (CurvatureCoefficient.coupling G T3 W (z • x).val) U R₁ S hR₁ hS
              (e v.1,(z : ℂ) • v.2) =
            ((z : ℂ) • (StableKernelComparison.realComplexEquivalence (D x.val)
              (CurvatureCoefficient.coupling G T3 W x.val) U R S hR hS v).1,
              (StableKernelComparison.realComplexEquivalence (D x.val)
                (CurvatureCoefficient.coupling G T3 W x.val) U R S hR hS v).2)

/-- Consume the actual geometric phase dictionary and construct the real
inverse at the second point. The complex inverse remains the SAME complex
linear map, and the comparison uses its genuine W correction. -/
theorem of_dictionary (G : P × E → F) (D : P × E → E →L[ℂ] F) (u : E)
    (a : MulAction Circle {x : P × E | u+x.2≠0 ∧ G x=0})
    (hp : CurvaturePhaseDictionary.Package (Z := Z) G D u a) :
    Package (Z := Z) G D u a := by
  let := a
  intro z x
  obtain ⟨hD,_,hC⟩ := hp z x
  refine ⟨hD,?_⟩
  intro T3 W U R S hR hS
  let C₀ := CurvatureCoefficient.coupling G T3 W x.val
  let C₁ := CurvatureCoefficient.coupling G T3 W (z • x).val
  have hc : C₁ = ((PhaseKernelStabilization.phaseEquiv (E := F) z).restrictScalars ℝ).toContinuousLinearMap.comp C₀ := hC T3 W
  refine ⟨PhaseStableComparison.kernelPhase (D x.val) C₀ C₁ z hc,
    PhaseStableComparison.transportedInverse z R,
    PhaseStableComparison.transportedInverse_right (D x.val) C₀ C₁ z hc R hR,
    fun _ => rfl,PhaseStableComparison.transportedInverse_phase z R,?_⟩
  exact PhaseStableComparison.comparison_natural (D x.val) C₀ C₁ z hc U R S hR hS
end IndexTheory.Index.CurvaturePhaseStableComparison
#lint- only unusedArguments simpNF synTaut
