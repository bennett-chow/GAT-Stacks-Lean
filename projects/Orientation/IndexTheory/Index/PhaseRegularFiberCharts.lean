import IndexTheory.Index.PositivePhaseFiberChart
import IndexTheory.Index.SWPhaseCurvatureIndex4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhaseRegularFiberCharts
open Set Topology
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4 UniversalPhaseSplit4

/-- Join the actual phase splitting and actual phase-restricted Fredholm index.
This constructs a finite-dimensional IFT chart of the two original equations;
regularity of the original curvature projection is the explicit local premise.
The constructed chart source remains in the actual positive-real phase patch. -/
abbrev regular_phase_fiber_charts {P E F Z : Type*}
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
          Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x))) :=
  fun x0 hx0 =>
    let ℓ := innerSL ℂ (u+x0.2)
    fun x (hx : x ∈ phaseSliceSet f u ℓ)
      (hregular : Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x)) =>
    let phaseData := hphase x0 hx0
    let atPoint := phaseData.2.2 x hx
    let R := Classical.choose atPoint.2.2
    let hs := Classical.choose_spec atPoint.2.2
    let indexData := hi x0 hx0 x hx
    And.intro indexData
      (PositivePhaseFiberChart.exists_positive_phase_fiber_chart (f := f) (g := g)
        u (u+x0.2) phaseData.2.1 hg hx
        (jointRightInverse R (phaseFunctional (A := P) ℓ) (0,Complex.I • (u+x.2)))
        hs.2.2.1 indexData.1 (indexData.2.2.mpr hregular))
end IndexTheory.Index.PhaseRegularFiberCharts
#lint- only unusedArguments simpNF synTaut
