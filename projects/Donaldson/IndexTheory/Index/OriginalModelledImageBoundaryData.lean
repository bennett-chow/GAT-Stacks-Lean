import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.OriginalImageBoundaryData
import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.RetainedFrontierRepresentatives
import IndexTheory.Index.TransportExactRetainedChart
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalModelledImageBoundaryData
open Set Metric Topology
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open RecenterSolutionQuotient RetainedRadiusLocalization
open scoped ContDiff
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- ONE original compact/free retained witness, with exact halfspace charts
at every point of its ENTIRE frontier in the literal original SW quotient.
Every inverse representative is transported by the same actual recentering. -/
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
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
        TransportExactRetainedChart.At f π δ r hr hf hπ x.val ℓ eQ y ∧
        let A := fderiv ℝ (EquivariantRadiusPhaseChart.radiusPhaseEquation f ℓ π (r^2)) x.val
        FiniteDimensional ℝ A.ker ∧ (Module.finrank ℝ A.ker : ℤ)=2*k-2 ∧ 1≤k ∧
          Nonempty (A.ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-2).toNat))


/-- Keep the SAME compact free retained witness and every exact original-image
chart, and derive the actual model for each such chart from the same physical
reference index and genuine regularity of the original residual equation. -/
theorem of_image_data
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun y => D y.1 (u+y.2))
    (hf1 : f1=fun y => B (u+y.2) (u+y.2)-(c+L y.1))
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P) (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (k : ℤ)
    (Hphase : OriginalPhaseBoundaryModel.SelfPhaseData G f1 u k)
    (hregular : ∀ y : P × E, u+y.2≠0 → G y=0 → f1 y=η →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f1 y))
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : OriginalImageBoundaryData.Data (W := W) G f1 p u η R hR heq hs) :
    Data (W := W) G f1 p u η k R hR heq hs := by
  obtain ⟨H,hf,hπ,hcharts⟩ := H0
  refine ⟨H,hf,hπ,?_⟩
  intro r hr hrε
  obtain ⟨eQ,hrep,hfront⟩ := hcharts r hr hrε
  refine ⟨eQ,hrep,?_⟩
  intro y hy
  obtain ⟨x,hx,ℓ,hphase,hchart⟩ := hfront y hy
  refine ⟨x,hx,ℓ,hphase,hchart,?_⟩
  obtain ⟨B0,hB0,e,he,hpos,qc,hxe,hei,hsource,htarget,hcenter,hcoord,hinverse⟩ := hchart
  have hphys : u+(recenter p u x.val).2=x.val.2 := by
    change u+(x.val.2-u)=x.val.2
    abel
  have hn : x.val.2≠0 := by
    intro hz
    have hh := hphase.2
    rw [hz,map_zero] at hh
    exact (lt_irrefl (0:ℝ)) hh
  have hGzero : G (recenter p u x.val)=0 := congrArg Prod.fst x.property
  have hFzero : f1 (recenter p u x.val)-η=0 := congrArg Prod.snd x.property
  have hreg := hregular (recenter p u x.val) (hphys ▸ hn) hGzero (sub_eq_zero.mp hFzero)
  exact OriginalPhaseBoundaryModel.actual_boundary_model G f1 D L B c u hG hf1 hg hB hinv
    T3 hl p η hη k Hphase R hR x.val x.property hreg ℓ hphase.2 r B0 hB0
end IndexTheory.Index.OriginalModelledImageBoundaryData
#lint- only unusedArguments simpNF synTaut
