import IndexTheory.Index.OriginalRetainedBoundaryData
import IndexTheory.Index.OriginalSameGraphRetained
import IndexTheory.Index.ReducibleSameGraphRetained
import IndexTheory.Index.OriginalSameGraphRetainedContract
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalRetainedBoundary
open Set Metric Topology
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Actual original equations produce ONE compact free retained region with
its entire projective frontier and exact local retained-quotient halfspace
charts at every point of the SAME frontier. Analytic compactness is explicit. -/
theorem exists_original_retained_boundary
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) :
    let f := equation G f1 p u η
    let R := rightInverse (D p) hD T3
    ∃ hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ (F × Z),
    ∃ heq : ∀ z x, f (fixedFirst P E z x)=fixedSecond F Z z (f x),
    ∃ hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η},
      OriginalRetainedBoundaryData.Data (W := (D p).ker) G f1 p u η R hR heq hs := by
  dsimp only
  obtain ⟨hR,heq,hs,H⟩ := OriginalSameGraphRetained.exists_original_same_graph_retained
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact
  refine ⟨hR,heq,hs,?_⟩
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  exact OriginalRetainedBoundaryData.of_original_data G f1 p u η
    (rightInverse (D p) hD T3) hR heq hs H
    (ha.1.differentiable (by simp) 0) (rightInverse_circle (D p) hD T3)
end IndexTheory.Index.OriginalRetainedBoundary
#lint- only unusedArguments simpNF synTaut
