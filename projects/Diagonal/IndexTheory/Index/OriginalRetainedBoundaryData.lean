import IndexTheory.Index.OriginalSameGraphRetainedContract
import IndexTheory.Index.RetainedCircleInvariants
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalRetainedBoundaryData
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

/-- Retain the original compact free region and its entire projective frontier,
and attach exact halfspace charts to its SAME recentered retained quotient.
The original region is still the image of precisely this retained set. -/
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) : Prop :=
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R hR
    ∃ H : OriginalSameGraphRetainedContract.Data (W := W) G f1 p u η R hR heq hs,
    let ε := H.choose
    let δ := H.choose_spec.2.choose
    ∃ hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0,
    ∃ hπ : ∀ (z : Circle) x, ‖π (UniversalCircle4.shiftCircle (0:E) z x)‖=‖π x‖,
    ∀ r : ℝ, ∀ hr : 0<r, r<ε →
    ∀ x : {x : P × E // f x=0},
      x ∈ frontier (LocalGraphExcision.exterior f π δ r) →
    ∃ ℓ : E →L[ℂ] ℂ, x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ ∧
      FixedRetainedBoundaryChart.ExactChart f π δ r hr hf hπ x.val ℓ

/-- The actual equivariant differential and SAME right inverse derive every
boundary chart for the chosen original retained witness. No positivity,
nonzero spinor, local equation or chart existence premise is added. -/
theorem of_original_data
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H : OriginalSameGraphRetainedContract.Data (W := W) G f1 p u η R hR heq hs)
    (hd : DifferentiableAt ℝ (equation G f1 p u η) 0)
    (hReq : ∀ z y, R (fixedSecond F Z z y)=fixedFirst P E z (R y)) :
    Data (W := W) G f1 p u η R hR heq hs := by
  refine ⟨H,?_⟩
  let f := equation G f1 p u η
  let ε := H.choose
  let δ := H.choose_spec.2.choose
  let φ := H.choose_spec.2.choose_spec.2.choose
  have hw := H.choose_spec.2.choose_spec.2.choose_spec.1
  obtain ⟨hf,hπ⟩ := RetainedCircleInvariants.actual_invariants f hd R hR
    (fixedFirst P E) (fixedSecond F Z) (fun _ _ => rfl) heq hReq
  refine ⟨hf,hπ,?_⟩
  intro r hr hrε x hx
  exact FixedRetainedBoundaryChart.at_entire_frontier R hR
    (fixedFirst P E) (fixedSecond F Z) heq ε δ φ hw hf hπ r hr hrε x hx
end IndexTheory.Index.OriginalRetainedBoundaryData
#lint- only unusedArguments simpNF synTaut
