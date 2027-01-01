import IndexTheory.Index.ActualOriginalNativeBoundaryData
import IndexTheory.Index.RetainedBoundaryManifold
import IndexTheory.Index.OriginalPhaseBoundaryModel
import IndexTheory.Index.FixedRetainedBoundaryChart
import IndexTheory.Index.RecoveryBoundaryCompatibility
import IndexTheory.Index.ActualRetainedInterior
import IndexTheory.Index.ActualRetainedBoundary
import IndexTheory.Index.ActualRetainedAtlas
import IndexTheory.Index.ActualRetainedNativeBoundaryData
import IndexTheory.Index.NativeAtlasTransport
import IndexTheory.Index.NativeBoundaryTransport
import IndexTheory.Index.SameRetainedFrontierImage
import IndexTheory.Index.OriginalOrbitTopology
import IndexTheory.Index.FrontierSubtypeTopology
import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.OriginalRetainedBoundaryData
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualOriginalSmoothBoundaryData
open Set Topology
open scoped ContDiff
open ReducibleEquationRecenter RetainedRadiusLocalization
open RadiusBoundaryChartData SplitSubmersionLevelSet EquivariantRadiusPhaseChart
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open OriginalProductCircleAction ActualRetainedAtlas FixedBoundaryModel RecenterSolutionQuotient
def Data (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) : Prop :=
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R0 hR0
    ∃ H : OriginalSameGraphRetainedContract.Data (W:=W) G f1 p u η R0 hR0 heq hs,
    ∃ hf : ∀ (z : Circle) y, f (UniversalCircle4.shiftCircle (0:E) z y)=0 ↔ f y=0,
    ∃ hπ : ∀ (z : Circle) y, ‖π (UniversalCircle4.shiftCircle (0:E) z y)‖=‖π y‖,
    ∀ r : ℝ, ∀ _ : 0<r, r<H.choose →
    let δ := H.choose_spec.2.choose
    let S := retainedSet f π δ r
    let act := RetainedPhysicalQuotient.physicalAction S (0:E)
      (retainedSet_invariant f π δ r hf hπ)
    let a1 := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f π δ r
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T
    ∃ eQ : UniversalCircleQuotient4.orbitQuotient act ≃ₜ I,
      (∀ x : S, (eQ (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val=
        @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1)
          (solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩)) ∧
    CompactSpace I ∧ T2Space I ∧ SecondCountableTopology I ∧
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin (2*k-2).toNat)))
      I,
      let := cs
      ∃ hm : IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))) ∞ I,
      let := hm
      (let := RetainedBoundaryManifold.chartedSpace (EuclideanSpace ℝ (Fin (2*k-2).toNat)) I;
        IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (2*k-2).toNat))) ∞
          ((RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I)) ∧
      CompactSpace ((RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I) ∧
      T2Space ((RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I) ∧
      SecondCountableTopology ((RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I) ∧
      (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I=
        {y : I | y.val ∈ frontier I} ∧
      Nonempty ((RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I ≃ₜ
        Projectivization ℂ W) ∧
      (∀ b : BoundaryData f π (r^2) S act (2*k-2).toNat, ChartDomainTransport.transport eQ b.chart ∈ cs.atlas) ∧
      (∀ i : InteriorData f S act (2*k-2).toNat,
        ChartDomainTransport.transport eQ (PositiveHalfspaceChart.interiorChart i.chart) ∈ cs.atlas)
/-- The SAME literal original retained image is compact, Hausdorff and
second-countable with the native finite halfspace atlas. Its ENTIRE native
boundary is exactly the original ambient frontier and is homeomorphic to the
actual kernel projectivization. Every chart and original representative is
retained. The entire native boundary now carries its actual induced boundaryless smooth atlas. No orientation, characteristic number or index formula is assumed. -/
theorem of_native_data
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalNativeBoundaryData.Data (W:=W) G f1 p u η k R0 hR0 heq hs) :
    Data (W:=W) G f1 p u η k R0 hR0 heq hs := by
  obtain ⟨H,hf,hπ,hcharts⟩ := H0
  refine ⟨H,hf,hπ,?_⟩
  intro r hr hrε
  obtain ⟨eQ,hrep,hc,ht,hsc,cs,hm,hboundary,hprojective,hb,hi⟩ := hcharts r hr hrε
  let := cs
  let := hm
  let := hc
  let := ht
  let := hsc
  exact ⟨eQ,hrep,hc,ht,hsc,cs,hm,
    RetainedBoundaryManifold.isManifold _ _,RetainedBoundaryManifold.compact _ _,
    RetainedBoundaryManifold.t2 _ _,RetainedBoundaryManifold.secondCountable _ _,
    hboundary,hprojective,hb,hi⟩
end IndexTheory.Index.ActualOriginalSmoothBoundaryData
#lint- only unusedArguments simpNF synTaut
