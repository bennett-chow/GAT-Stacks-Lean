import IndexTheory.Index.OriginalRetainedBoundaryData
import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.RetainedFrontierRepresentatives
import IndexTheory.Index.TransportExactRetainedChart
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalImageBoundaryData
open Set Metric Topology
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open RecenterSolutionQuotient RetainedRadiusLocalization
open scoped ContDiff
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- ONE original compact/free retained witness, with exact halfspace charts
at every point of its ENTIRE frontier in the literal original SW quotient.
Every inverse representative is transported by the same actual recentering. -/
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
    let S := retainedSet f π δ r
    let a0 := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f π δ r hf hπ)
    let a1 := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f π δ r
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T
    ∃ eQ : UniversalCircleQuotient4.orbitQuotient a0 ≃ₜ I,
      (∀ x : S, (eQ (@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) x)).val=
        @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1)
          (solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩)) ∧
      ∀ y : I, y.val ∈ frontier I →
      ∃ x : {x : P × E // f x=0}, x ∈ frontier (LocalGraphExcision.exterior f π δ r) ∧
      ∃ ℓ : E →L[ℂ] ℂ, x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ ∧
        TransportExactRetainedChart.At f π δ r hr hf hπ x.val ℓ eQ y

/-- This joins the actual SAME-region quotient comparison and every actual
upstairs boundary chart. No chart on the original image is assumed. -/
theorem of_recentered_data
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : OriginalRetainedBoundaryData.Data (W := W) G f1 p u η R hR heq hs) :
    Data (W := W) G f1 p u η R hR heq hs := by
  obtain ⟨H,hf,hπ,hcharts⟩ := H0
  refine ⟨H,hf,hπ,?_⟩
  intro r hr hrε
  let f := equation G f1 p u η
  let π := kernelProjection (fderiv ℝ f 0) R hR
  let δ := H.choose_spec.2.choose
  have hw := H.choose_spec.2.choose_spec.2.choose_spec.1
  have ho := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
  have hc := (hw.2.2.2.2.2.2 r hr hrε).1
  obtain ⟨eQ,hrep⟩ := SameRetainedOriginalImage.exists_same_retained_homeomorph
    G f1 p u η hs π δ r hf hπ hc
  refine ⟨eQ,hrep,?_⟩
  intro y hy
  let a1 := originalSolutionAction G f1 u η hs
  let := a1
  let : ContinuousSMul Circle {x : P × E // G x=0 ∧ f1 x=η} :=
    RetainedPhysicalQuotient.continuous_actual_action _ u a1 (fun _ _ => rfl)
  obtain ⟨x,hx,_,hqx⟩ := RetainedFrontierRepresentatives.exists_frontier_representative
    (solutionHomeomorph G f1 p u η) (LocalGraphExcision.exterior f π δ r) hc ho.1 y.val hy
  obtain ⟨ℓ,hphase,hchart⟩ := hcharts r hr hrε x hx
  obtain ⟨xS,hxS,himage⟩ := TransportExactRetainedChart.of_exact_chart f π δ r hr hf hπ
    x.val ℓ eQ hchart
  refine ⟨x,hx,ℓ,hphase,?_⟩
  have hyEq : eQ (@Quotient.mk _ (@MulAction.orbitRel Circle _ _
      (RetainedPhysicalQuotient.physicalAction (retainedSet f π δ r) (0:E)
        (retainedSet_invariant f π δ r hf hπ))) xS)=y := by
    apply Subtype.ext
    rw [hrep]
    have he : (⟨xS.val,xS.property.1⟩ : {x : P × E // f x=0})=x := Subtype.ext hxS
    rw [he]
    exact hqx
  exact hyEq ▸ himage
end IndexTheory.Index.OriginalImageBoundaryData
#lint- only unusedArguments simpNF synTaut
