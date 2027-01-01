import IndexTheory.Index.SameGraphRetainedContract
import IndexTheory.Index.RecenterSolutionQuotient
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalSameGraphRetainedContract
open Set Metric Topology
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open ZeroSetCircleExcision RecenterSolutionQuotient
open scoped ContDiff
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Original-fiber transport of ONE explicit graph witness; all retained-region
outputs use exactly its projection, recovery radius and graph radius. -/
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) : Prop :=
    let f := equation G f1 p u η
    let := zeroAction f (fixedFirst P E) (fixedSecond F Z) heq
    let := originalSolutionAction G f1 u η hs
    let eS := solutionHomeomorph G f1 p u η
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ φ : (fderiv ℝ f 0).ker → P × E,
      SameGraphRetainedContract.Witness (W := W) f Set.univ R hR
        (fixedFirst P E) (fixedSecond F Z) heq ε δ φ ∧
    ∀ r : ℝ, 0 < r → r < ε →
      let upstairs := eS '' LocalGraphExcision.exterior f
        (kernelProjection (fderiv ℝ f 0) R hR) δ r
      let retained := Quotient.mk
        (MulAction.orbitRel Circle {x : P × E // G x=0 ∧ f1 x=η}) '' upstairs
      (∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        z • x ∈ upstairs ↔ x ∈ upstairs) ∧
      IsCompact upstairs ∧ IsCompact retained ∧
      Nonempty (frontier retained ≃ₜ Projectivization ℂ W) ∧
      (∀ x ∈ upstairs, u+x.val.2≠0) ∧
      (∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        x ∈ upstairs → z • x=x → z=1) ∧
      (∃ b : ℝ, 0<b ∧ ∀ x ∈ upstairs, b≤‖u+x.val.2‖)
end IndexTheory.Index.OriginalSameGraphRetainedContract
#lint- only unusedArguments simpNF synTaut
