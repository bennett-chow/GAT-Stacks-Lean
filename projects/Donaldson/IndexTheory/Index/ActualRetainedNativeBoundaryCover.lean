import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.RecoveryBoundaryCompatibility
import IndexTheory.Index.ActualRetainedInterior
import IndexTheory.Index.ActualRetainedBoundary
import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.ActualRetainedBoundaryLocus
import IndexTheory.Index.RetainedFrontierOrbit
import IndexTheory.Index.ActualRetainedNativeBoundaryData
import IndexTheory.Index.OriginalRetainedBoundaryData
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualRetainedNativeBoundaryCover
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization
open RadiusBoundaryChartData SplitSubmersionLevelSet EquivariantRadiusPhaseChart
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open OriginalProductCircleAction ActualRetainedAtlas FixedBoundaryModel
/-- The SAME original compact retained witness admits a native finite halfspace
atlas at EVERY quotient point. The frontier chart, nonfrontier chart, physical
nonvanishing, same-index finite models and all four overlap compatibilities are
produced from the original data. Both families of exact actual charts remain
in the atlas. Its ENTIRE native boundary is the actual original frontier image.
Orientation and characteristic-number arguments remain separate. -/
theorem exists_native_boundary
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
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)

    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : OriginalRetainedBoundaryData.Data (W:=W) G f1 p u η R0 hR0 heq hs) :
    ActualRetainedNativeBoundaryData.Data (W:=W) G f1 p u η k R0 hR0 heq hs := by
  let H := H0.choose
  have hf := H0.choose_spec.choose
  have hπ := H0.choose_spec.choose_spec.choose
  have hcharts := H0.choose_spec.choose_spec.choose_spec
  refine ⟨H,hf,hπ,?_⟩
  intro r hr hrε
  let f := equation G f1 p u η
  let π := kernelProjection (fderiv ℝ f 0) R0 hR0
  let δ := H.choose_spec.2.choose
  let S := retainedSet f π δ r
  let act := RetainedPhysicalQuotient.physicalAction S (0:E)
    (retainedSet_invariant f π δ r hf hπ)
  have hδ : 0<δ := H.choose_spec.2.choose_spec.1
  have hlocal : ∀ q : UniversalCircleQuotient4.orbitQuotient act,
      (q ∈ RetainedFrontierOrbit.frontierImage f π δ r act ∧
        ∃ b : BoundaryData f π (r^2) S act (2*k-2).toNat,
          q ∈ b.quotientChart.source ∧ (b.quotientChart q).val.2=0) ∨
      (q ∉ RetainedFrontierOrbit.frontierImage f π δ r act ∧
        ∃ i : InteriorData f S act (2*k-2).toNat, q ∈ i.quotientChart.source) := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : (⟨x.val,x.property.1⟩ : {y : P × E // f y=0}) ∈
          frontier (LocalGraphExcision.exterior f π δ r)
      · obtain ⟨ℓ,hphase,HC⟩ := hcharts r hr hrε ⟨x.val,x.property.1⟩ hx
        obtain ⟨C,_,_,_,⟨coords⟩,_,qC,hC,hcenter,hcoord⟩ :=
          ActualRetainedBoundary.exists_modelled_chart G f1 D L B c u hG hf1 hg hB hinv
            T3 hl p η hη k Hphase hregular R0 hR0 δ r hr hf hπ x ℓ hphase HC
        refine Or.inl ⟨(RetainedFrontierOrbit.mem_frontierImage_iff f π δ r hf hπ act
          (fun _ _ => rfl) x).mpr hx,⟨ℓ,_,C,coords,qC,hC⟩,hcenter,?_⟩
        exact congrArg Prod.snd hcoord
      · obtain ⟨I,_,_,_,⟨coords⟩,_,qI,hI,hcenter,_⟩ :=
          ActualRetainedInterior.exists_actual_interior G f1 D L B c u hG hf1 hg hB hinv
            T3 hl p η hη k Hphase hregular π δ r hδ hr hf hπ x hx
        exact Or.inr ⟨fun hh => hx ((RetainedFrontierOrbit.mem_frontierImage_iff
          f π δ r hf hπ act (fun _ _ => rfl) x).mp hh),
          ⟨innerSL ℂ x.val.2,_,I,coords,qI,hI⟩,hcenter⟩
  have ha := equation_analysis G f1 D L B c u hG hf1 hg hB hinv p η hη
  let : InnerProductSpace ℝ (D p).ker := ReducibleRadialCharts.compatibleRealInner (D p).ker
  let eK := OriginalPhaseBoundaryModel.reducibleKernelIsometry
    G f1 D L T3 hl p u η ha.2.2.1
  exact ActualRetainedBoundaryLocus.exists_manifold_with_boundary f π (r^2) S hf hπ
    (retainedSet_invariant f π δ r hf hπ) act (fun _ _ => rfl) eK (2*k-2).toNat
    (RetainedFrontierOrbit.frontierImage f π δ r act) hlocal
end IndexTheory.Index.ActualRetainedNativeBoundaryCover
#lint- only unusedArguments simpNF synTaut
