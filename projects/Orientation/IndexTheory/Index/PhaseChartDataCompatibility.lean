import IndexTheory.Index.PhaseChartDataFromRegular
import IndexTheory.Index.SWPhaseCurvatureIndex4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhaseChartDataCompatibility
open Set Topology
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4 UniversalPhaseSplit4

/-- Physical Dirac zero-fibers and the actual invariant curvature level are
preserved by the genuine shifted circle action. -/
theorem physical_joint_fiber_invariant {P E F Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : P × E → F) (g : P × E → Z) (D : P → E →L[ℂ] F) (u : E)
    (hf : f=fun x => D x.1 (u+x.2))
    (hinv : ∀ (z : Circle) x, g (UniversalCircle4.shiftCircle u z x)=g x) (η : Z) :
    ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
      g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η) := by
  intro z x
  have he : f (UniversalCircle4.shiftCircle u z x)=(z : ℂ) • f x := by
    rw [hf]
    change D x.1 (u+((z : ℂ) • (u+x.2)-u))=(z : ℂ) • D x.1 (u+x.2)
    have hh : u+((z : ℂ) • (u+x.2)-u)=(z : ℂ) • (u+x.2) := by abel
    rw [hh,map_smul]
  rw [he,hinv]
  simp only [smul_eq_zero,Circle.coe_ne_zero,false_or]

/-- Join the actual phase splitting and actual phase-restricted Fredholm index.
This packages a constructed finite-dimensional chart of the two original equations;
regularity of the original curvature projection is the explicit local premise.
The constructed chart source remains in the actual positive-real phase patch. -/
abbrev regular_charts_with_compatible_changes {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (D : P → E →L[ℂ] F) (u : E)
    [CompleteSpace P] [CompleteSpace E]
    (hg : ContDiff ℝ ∞ g)
    (hphase :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      let L := phaseFunctional (A := P) ℓ
      x0 ∈ phaseSliceSet f u ℓ ∧ ContDiff ℝ ∞ J ∧
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (fderiv ℝ f x) (0,Complex.I • (u+x.2))=0 ∧
        L (0,Complex.I • (u+x.2))=(ℓ (u+x.2)).re ∧
        ∃ R : F →L[ℝ] P × E,
          (fderiv ℝ f x).comp R=ContinuousLinearMap.id ℝ F ∧
          HasFDerivAt J ((fderiv ℝ f x).prod L) x ∧
          (fderiv ℝ J x).comp (jointRightInverse R L (0,Complex.I • (u+x.2)))=
            ContinuousLinearMap.id ℝ (F × ℝ) ∧
          (∀ y : F × ℝ,
            jointRightInverse R L (0,Complex.I • (u+x.2)) y=
              R y.1+((y.2-L (R y.1))/(ℓ (u+x.2)).re) • (0,Complex.I • (u+x.2))) ∧
          ∃ S : F →L[ℝ] L.ker,
            ((fderiv ℝ f x).comp L.ker.subtypeL).comp S=ContinuousLinearMap.id ℝ F )
    (hi : ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (LevelSetFredholmCriticalValues.restrictedDerivative J g x).IsFredholm ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative J g x).toLinearMap.index =
          2*(D x.1).toLinearMap.index-1 ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative J g x) ↔
          Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x)))
    (hG : f=fun x => D x.1 (u+x.2))
    (hinv : ∀ (z : Circle) x, g (UniversalCircle4.shiftCircle u z x)=g x) :=
  fun x0 hx0 x (hx : x ∈ phaseSliceSet f u (innerSL ℂ (u+x0.2)))
    (hr : Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x))
    y0 hy0 y (hy : y ∈ phaseSliceSet f u (innerSL ℂ (u+y0.2)))
    (hs : Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g y))
    (η : Z) (hxe : g x=η) (hye : g y=η) =>
    let one := PhaseChartDataFromRegular.regular_phase_chart_data f g D u hg hphase hi x0 hx0 x hx hr
    let two := PhaseChartDataFromRegular.regular_phase_chart_data f g D u hg hphase hi y0 hy0 y hy hs
    let inv := physical_joint_fiber_invariant f g D u hG hinv η
    show ∃ A : PositivePhaseChartData.Data f g u (u+x0.2) x,
      ∃ B : PositivePhaseChartData.Data f g u (u+y0.2) y,
        (Module.finrank ℝ (PositivePhaseChartData.derivative f g u (u+x0.2) x).ker : ℤ)=
          2*(D x.1).toLinearMap.index-1 ∧
        (Module.finrank ℝ (PositivePhaseChartData.derivative f g u (u+y0.2) y).ker : ℤ)=
          2*(D y.1).toLinearMap.index-1 ∧
        SplitSubmersionLevelSet.kernelProjection _ A.rightInverse A.comp_rightInverse x ∈
          SplitSubmersionLevelSet.parameterDomain A.chart ((0,0),η) ∧
        SplitSubmersionLevelSet.kernelProjection _ B.rightInverse B.comp_rightInverse y ∈
          SplitSubmersionLevelSet.parameterDomain B.chart ((0,0),η) ∧
        PositivePhaseChartData.Data.Compatible A B η inv from by
      let A := Classical.choice one.2
      let B := Classical.choice two.2
      have hxpar := A.center_mem_parameterDomain
      have hypar := B.center_mem_parameterDomain
      rw [hxe] at hxpar
      rw [hye] at hypar
      exact ⟨A,B,A.dimension.trans one.1.2.1,B.dimension.trans two.1.2.1,hxpar,hypar,
        PositivePhaseChartData.Data.compatible A B η inv⟩
end IndexTheory.Index.PhaseChartDataCompatibility
#lint- only unusedArguments simpNF synTaut
