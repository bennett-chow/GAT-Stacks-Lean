import IndexTheory.Index.ComplexCurvatureStabilization
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CurvatureCoefficient
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual coefficient component, defined without an existential choice. -/
def coefficient (G : P × E → F) (x : P × E) : P →L[ℝ] F :=
  (fderiv ℝ G x).comp (ContinuousLinearMap.inl ℝ P E)

/-- Actual norm continuity of the coefficient operator follows from the
actual smooth universal map, with the original inherited normed spaces. -/
theorem continuous_coefficient (G : P × E → F) (hG : ContDiff ℝ ∞ G) :
    Continuous (coefficient G) := by
  unfold coefficient
  exact (hG.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The original real W is coupled to the Dirac target through the actual
coefficient component and the actual two-sided Hodge inverse T3. -/
def coupling (G : P × E → F) (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z)
    (x : P × E) : W →L[ℝ] F :=
  (coefficient G x).comp (T3.comp W.subtypeL)

theorem continuous_coupling (G : P × E → F) (hG : ContDiff ℝ ∞ G)
    (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z) : Continuous (coupling G T3 W) :=
  (continuous_coefficient G hG).clm_comp continuous_const

end IndexTheory.Index.CurvatureCoefficient
namespace IndexTheory.Index.ComplexCurvatureCoefficient
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every coefficient B exported by the actual universal formula is the
specified derivative component. Consequently its W-coupling belongs to the
same norm-continuous family, rather than an arbitrary pointwise choice. -/
theorem of_full_split
    (G : P × E → F) (x : P × E) (D : E →L[ℂ] F) (b : P → F)
    (Q R : (P × E →L[ℝ] F) → Prop)
    (hs : ContDiff ℝ ∞ G ∧ ∃ U : P × E →L[ℝ] F,
      (∀ p v, U (p,v) = D v + b p) ∧ Q U ∧ R U ∧ Function.Surjective U ∧
        HasFDerivAt G U x ∧ ∃ S : F →L[ℝ] P × E,
          U.comp S = ContinuousLinearMap.id ℝ F) :
    (fderiv ℝ G x).comp (ContinuousLinearMap.inr ℝ P E) = D.restrictScalars ℝ ∧
    Continuous (CurvatureCoefficient.coefficient G) ∧
      (∀ p, CurvatureCoefficient.coefficient G x p = b p) ∧
      (∀ B : P →L[ℝ] F, (∀ p, B p = b p) → B = CurvatureCoefficient.coefficient G x) ∧
      ∀ (T3 : Z →L[ℝ] P) (W : Submodule ℝ Z),
        Continuous (CurvatureCoefficient.coupling G T3 W) ∧
        ∀ B : P →L[ℝ] F, (∀ p, B p = b p) →
          B.comp (T3.comp W.subtypeL) = CurvatureCoefficient.coupling G T3 W x := by
  obtain ⟨hg,U,hform,_,_,_,hder,_,_⟩ := hs
  have hb (p : P) : CurvatureCoefficient.coefficient G x p = b p := by
    change (fderiv ℝ G x) (p,0) = b p
    rw [hder.fderiv,hform,map_zero,zero_add]
  have hu (B : P →L[ℝ] F) (hB : ∀ p, B p = b p) :
      B = CurvatureCoefficient.coefficient G x := by
    ext p
    exact (hB p).trans (hb p).symm
  refine ⟨?_,CurvatureCoefficient.continuous_coefficient G hg,hb,hu,?_⟩
  · rw [hder.fderiv]
    exact ComplexCurvatureStabilization.real_slice D U b hform
  intro T3 W
  refine ⟨CurvatureCoefficient.continuous_coupling G hg T3 W,?_⟩
  intro B hB
  rw [hu B hB]
  rfl

end IndexTheory.Index.ComplexCurvatureCoefficient
#lint- only unusedArguments simpNF synTaut
