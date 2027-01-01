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
namespace IndexTheory.Index.ActualOriginalNativeBoundaryData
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
      IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))) ∞ I ∧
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
retained. No orientation, characteristic number or index formula is assumed. -/
theorem of_retained_data
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R0 : (F × Z) →L[ℝ] P × E)
    (hR0 : (fderiv ℝ (equation G f1 p u η) 0).comp R0=ContinuousLinearMap.id ℝ _)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualRetainedNativeBoundaryData.Data (W:=W) G f1 p u η k R0 hR0 heq hs) :
    Data (W:=W) G f1 p u η k R0 hR0 heq hs := by
  obtain ⟨H,hf,hπ,hcharts⟩ := H0
  refine ⟨H,hf,hπ,?_⟩
  intro r hr hrε
  let f := equation G f1 p u η
  let π := kernelProjection (fderiv ℝ f 0) R0 hR0
  let δ := H.choose_spec.2.choose
  have hw := H.choose_spec.2.choose_spec.2.choose_spec.1
  have ho := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
  have hc := (hw.2.2.2.2.2.2 r hr hrε).1
  obtain ⟨eQ,hrep⟩ := SameRetainedOriginalImage.exists_same_retained_homeomorph
    G f1 p u η hs π δ r hf hπ hc
  obtain ⟨cs,hm,hboundary,hb,hi⟩ := hcharts r hr hrε
  let a1 := originalSolutionAction G f1 u η hs
  let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f π δ r
  let retained := @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T
  let : T2Space (UniversalCircleQuotient4.orbitQuotient a1) :=
    OriginalOrbitTopology.original_quotient_t2 G f1 u η hs
  let hcI : CompactSpace retained := isCompact_iff_compactSpace.mp ho.2.2.1
  let csI := NativeAtlasTransport.chartedSpace cs eQ
  let := csI
  let hmI : IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))) ∞ retained :=
    NativeAtlasTransport.isManifold _ cs hm eQ
  have hBF : (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary retained=
      {y : retained | y.val ∈ frontier retained} := by
    rw [NativeBoundaryTransport.boundary _ cs eQ,hboundary]
    exact SameRetainedFrontierImage.entire_frontier_image G f1 p u η hs π δ r hf hπ hc ho.1 eQ hrep
  obtain ⟨eProj⟩ := ho.2.2.2.1
  refine ⟨eQ,hrep,hcI,inferInstance,
    OriginalOrbitTopology.secondCountable_of_compact_halfspace_atlas (2*k-2).toNat csI hcI,
    csI,hmI,hBF,?_,?_,?_⟩
  · exact ⟨((Homeomorph.setCongr hBF).trans
      (FrontierSubtypeTopology.homeomorph retained ho.2.2.1.isClosed)).trans eProj⟩
  · intro b
    exact NativeAtlasTransport.mem_atlas cs eQ b.chart (hb b)
  · intro i
    exact NativeAtlasTransport.mem_atlas cs eQ (PositiveHalfspaceChart.interiorChart i.chart) (hi i)
end IndexTheory.Index.ActualOriginalNativeBoundaryData
#lint- only unusedArguments simpNF synTaut
