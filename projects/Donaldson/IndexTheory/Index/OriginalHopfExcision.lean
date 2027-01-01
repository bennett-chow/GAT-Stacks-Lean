import IndexTheory.Index.ActualOriginalHopfData
import IndexTheory.Index.OriginalSmoothBoundaryExcision
import IndexTheory.Index.ReducibleSameGraphRadius
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.OriginalHopfExcision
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

omit [CompleteSpace P] in
/-- The actual reducible block derivative supplies the isometry and weight-one
action required for the Hopf restriction on the SAME already chosen smooth
excision. No differentiability, equivariance or abstract kernel model is added. -/
theorem of_smooth_boundary
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (k : ℤ) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp (rightInverse (D p) hD T3)=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔ x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalSmoothBoundaryData.Data (W := (D p).ker) G f1 p u η k
      (rightInverse (D p) hD T3) hR heq hs) :
    let := hfinite
    ActualOriginalHopfData.Data G f1 p u η k (rightInverse (D p) hD T3) hR heq hs H0 := by
  let := hfinite
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  have hd := ha.2.2.1
  let eK : (D p).ker ≃ₗᵢ[ℝ] (fderiv ℝ (equation G f1 p u η) 0).ker :=
    (kernelEquiv (D p) L T3 hl).trans
      (LinearIsometryEquiv.ofEq (block (D p) L).ker (fderiv ℝ (equation G f1 p u η) 0).ker
        (congrArg (fun A : (P × E) →L[ℝ] F × Z => A.ker) hd.symm))
  exact ActualOriginalHopfData.of_same_witness G f1 p u η k
    (rightInverse (D p) hD T3) hR heq hs H0
    (ha.1.differentiable (by simp) 0) (rightInverse_circle (D p) hD T3) eK (fun _ _ => rfl)

/-- Actual reducible geometry, compactness and regularity now construct one
smooth retained witness together with its genuine extending weight-one line and
complex-linear Hopf identification over the entire SAME native boundary. -/
theorem exists_original_hopf_excision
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
      ActualOriginalHopfData.Data G f1 p u η k R hR heq hs H0 := by
  let := hfinite
  obtain ⟨hR,heq,hs,H0⟩ := OriginalSmoothBoundaryExcision.exists_original_native_excision
    G f1 D L B c u hG hf1 hg hB hinv k Hphase T3 hr hl p η hη hD hfinite hcompact hregular
  exact ⟨hR,heq,hs,H0,of_smooth_boundary G f1 D L B c u hG hf1 hg hB hinv k T3 hl p η hη hD hfinite hR heq hs H0⟩
end IndexTheory.Index.OriginalHopfExcision
#lint- only unusedArguments simpNF synTaut
