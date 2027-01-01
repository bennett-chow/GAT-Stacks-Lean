import IndexTheory.Index.PhaseChartDataCompatibility
import IndexTheory.Index.RegularFiberQuotientCompatibility
import IndexTheory.Index.SWPhaseCurvatureIndex4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhaseQuotientCompatibility
open Set Topology
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4 UniversalPhaseSplit4

/-- Join the actual phase splitting and actual phase-restricted Fredholm index.
This packages a constructed finite-dimensional chart of the two original equations;
regularity of the original curvature projection is the explicit local premise.
The constructed chart source remains in the actual positive-real phase patch. -/
abbrev regular_quotient_charts {P E F Z : Type*}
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
    let inv := PhaseChartDataCompatibility.physical_joint_fiber_invariant f g D u hG hinv η
    let act := RegularFiberQuotientChart.physicalAction f g u η inv
    show ∃ A : PositivePhaseChartData.Data f g u (u+x0.2) x,
      ∃ B : PositivePhaseChartData.Data f g u (u+y0.2) y,
      ∃ eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
        (PositivePhaseChartData.derivative f g u (u+x0.2) x).ker,
      ∃ eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
        (PositivePhaseChartData.derivative f g u (u+y0.2) y).ker,
        (Module.finrank ℝ (PositivePhaseChartData.derivative f g u (u+x0.2) x).ker : ℤ)=
          2*(D x.1).toLinearMap.index-1 ∧
        (Module.finrank ℝ (PositivePhaseChartData.derivative f g u (u+y0.2) y).ker : ℤ)=
          2*(D y.1).toLinearMap.index-1 ∧
        RegularFiberQuotientCompatibility.Spec A η act eA ∧
        RegularFiberQuotientCompatibility.Spec B η act eB ∧
        ContDiffOn ℝ ∞ (eA.symm.trans eB) (eA.symm.trans eB).source ∧
        ContDiffOn ℝ ∞ (eB.symm.trans eA) (eB.symm.trans eA).source ∧
        (eA.symm.trans eB).source=
          PhaseFiberTransition.overlap u (innerSL ℂ (u+y0.2)) A.chart B.chart η ∧
        (∀ v ∈ (eA.symm.trans eB).source,
          (eA.symm.trans eB) v=
            PhaseFiberTransition.transition u (innerSL ℂ (u+y0.2))
              (PositivePhaseChartData.derivative f g u (u+y0.2) y)
              B.rightInverse B.comp_rightInverse A.chart η v) from by
      let A := Classical.choice one.2
      let B := Classical.choice two.2
      have hc := RegularFiberQuotientChart.physicalAction_continuous f g u η inv
      have ha : ∀ (z : Circle) (q : RegularFiberQuotientPatch.equationFiber f g η),
          (@SMul.smul Circle _ act.toSMul z q).val=UniversalCircle4.shiftCircle u z q.val :=
        fun _ _ => rfl
      obtain ⟨eA,hA⟩ := RegularFiberQuotientCompatibility.exists_spec A η hxe inv act hc ha
      obtain ⟨eB,hB⟩ := RegularFiberQuotientCompatibility.exists_spec B η hye inv act hc ha
      exact ⟨A,B,eA,eB,A.dimension.trans one.1.2.1,B.dimension.trans two.1.2.1,hA,hB,
        RegularFiberQuotientCompatibility.smooth_transition A B η inv act ha eA eB hA hB,
        RegularFiberQuotientCompatibility.smooth_transition B A η inv act ha eB eA hB hA,
        RegularFiberQuotientCompatibility.exact_overlap A B η inv act ha eA eB hA hB,
        fun _ hv => RegularFiberQuotientCompatibility.exact_transition A B η inv act ha eA eB hA hB hv⟩

end IndexTheory.Index.PhaseQuotientCompatibility
#lint- only unusedArguments simpNF synTaut
