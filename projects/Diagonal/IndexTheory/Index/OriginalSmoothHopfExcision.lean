import IndexTheory.Index.ActualOriginalLineSmooth
import IndexTheory.Index.ActualOriginalSmoothHopfData
import IndexTheory.Index.OriginalHopfExcision
import IndexTheory.Index.ActualOriginalHopfData
import IndexTheory.Index.OriginalSmoothBoundaryExcision
import IndexTheory.Index.ReducibleSameGraphRadius
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.OriginalSmoothHopfExcision
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual reducible geometry, compactness and regularity now construct one
smooth retained witness together with its genuine extending weight-one line and
complex-linear Hopf identification over the entire SAME native boundary. -/
theorem exists_original_smooth_hopf_excision
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (k : ℤ) (Hphase : OriginalPhaseBoundaryModel.SelfPhaseData G f1 u k)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (hregular : ∀ y : P × E, u+y.2≠0 → G y=0 → f1 y=η →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f1 y)) :
    let := hfinite
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ heq : ∀ z x, f (fixedFirst P E z x)=fixedSecond F Z z (f x),
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔ x ∈ {x | G x=0 ∧ f1 x=η},
    ∃ H0 : ActualOriginalSmoothBoundaryData.Data (W := (D p).ker) G f1 p u η k R hR heq hs,
      ActualOriginalSmoothHopfData.Data G f1 p u η k R hR heq hs H0 := by
  let := hfinite
  obtain ⟨hR,heq,hs,H0,hHopf⟩ := OriginalHopfExcision.exists_original_hopf_excision
    G f1 D L B c u hG hf1 hg hB hinv k Hphase T3 hr hl p η hη hD hfinite hcompact hregular
  refine ⟨hR,heq,hs,H0,?_⟩
  apply ActualOriginalSmoothHopfData.combine G f1 p u η k (rightInverse (D p) hD T3) hR heq hs H0 hHopf
  exact ActualOriginalLineSmooth.of_native_data G f1 D L B c u hG hf1 hg hB hinv
    T3 hl p η hη k Hphase hregular (rightInverse (D p) hD T3) hR heq hs H0
end IndexTheory.Index.OriginalSmoothHopfExcision
#lint- only unusedArguments simpNF synTaut
