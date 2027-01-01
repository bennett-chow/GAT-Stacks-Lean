import IndexTheory.Index.ActualOriginalSmoothBoundaryData
import IndexTheory.Index.SameWitnessHopfConsumer
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.ActualOriginalHopfData
open Set Topology Bundle
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open RecenterSolutionQuotient RetainedPhysicalQuotient LocalGraphExcision
open OrbitPrincipalFiber OrbitAssociatedLine FixedBoundaryModel
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere)
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W] [FiniteDimensional ℂ W]

/-- The same chosen original smooth-boundary witness is enhanced by a genuine
weight-one line over its literal retained image. The restriction homeomorphism
is complex-linear on fibers over the ENTIRE native boundary of its SAME atlas. -/
def Data
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔ x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalSmoothBoundaryData.Data (W := W) G f1 p u η k R hR heq hs) : Prop :=
    let H := H0.choose
    let f := equation G f1 p u η
    let projK := kernelProjection (fderiv ℝ f 0) R hR
    let S₀ := {x | G x=0 ∧ f1 x=η}
    ∀ r : ℝ, ∀ hr : 0<r, ∀ hrε : r<H.choose,
    let δ := H.choose_spec.2.choose
    let T := solutionHomeomorph G f1 p u η '' exterior f projK δ r
    let hret := H.choose_spec.2.choose_spec.2.choose_spec.2 r hr hrε
    let native := H0.choose_spec.choose_spec.choose_spec r hr hrε
    let a₀ := originalSolutionAction G f1 u η hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hret.1
    let a := physicalAction (ambientRetained T) u hS
    let : MulAction Circle (ambientRetained T) := a
    let : ContinuousSMul Circle (ambientRetained T) := continuous_actual_action _ u a (fun _ _ => rfl)
    let hnS : ∀ x : ambientRetained T, u+x.val.2≠0 := by
      intro x
      obtain ⟨y,hy,hyx⟩ := x.property
      rw [← hyx]
      exact hret.2.2.2.2.1 y hy
    let : IsCancelSMul Circle (ambientRetained T) := PhysicalPrincipalBundle.freeAction _ u (fun _ _ => rfl) hnS
    let : FiberBundle Circle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.fiberBundle _ u (fun _ _ => rfl) hnS
    let : Bundle.IsPrincipalBundle (Fiber (X := ambientRetained T)) := PhysicalPrincipalBundle.principalBundle _ u (fun _ _ => rfl) hnS
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    ∃ cs : ChartedSpace (Halfspace (EuclideanSpace ℝ (Fin (2*k-2).toNat))) I,
    cs=native.choose_spec.2.2.2.2.choose ∧
    let := cs
    ∃ h : C(UnitSphere W,ambientRetained T), Function.Injective h ∧
    ∃ hmap : ∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val,
    range h={x : ambientRetained T | retainedInclusion T x ∈ frontier T} ∧
    ∃ eQ : QuotientBase (X := ambientRetained T) ≃ₜ I,
      (∀ x : ambientRetained T, (eQ (projection x)).val=
        @Quotient.mk S₀ (@MulAction.orbitRel Circle _ _ a₀) (retainedInclusion T x)) ∧
    ∃ eB : Projectivization ℂ W ≃ₜ
      (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin (2*k-2).toNat))).boundary I,
    let L := (eQ.symm : I → QuotientBase (X := ambientRetained T)) *ᵖ (Line (X := ambientRetained T) 1)
    VectorBundle ℂ ℂ L ∧ (∀ y, Module.finrank ℂ (L y)=1) ∧
    (∀ q, Nonempty (L (eB q).val ≃L[ℂ] ComplexHopfAtlas.AssociatedLine 1 q)) ∧
    (∃ eL : TotalSpace ℂ (ComplexHopfAtlas.AssociatedLine (E := W) 1) ≃ₜ
      TotalSpace ℂ ((fun q => (eB q).val) *ᵖ L), BundleLinearHomeomorph.LinearOnFibers _ _ eL) ∧
    (∀ q, (eB q).val=eQ (HopfRestriction.baseMap h (fun z x => Subtype.ext (hmap z x)) q))

/-- Attach the proven associated line to the unchanged chosen smooth-boundary
witness. All compactness, nonzero, sphere-image and native-boundary premises are
discharged from that SAME witness; the actual kernel isometry stays explicit. -/
theorem of_same_witness
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) (k : ℤ)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔ x ∈ {x | G x=0 ∧ f1 x=η})
    (H0 : ActualOriginalSmoothBoundaryData.Data (W := W) G f1 p u η k R hR heq hs)
    (hf : DifferentiableAt ℝ (equation G f1 p u η) 0)
    (hReq : ∀ z y, R (fixedSecond F Z z y)=fixedFirst P E z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ (equation G f1 p u η) 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : P × E)=fixedFirst P E z (eK v)) :
    Data G f1 p u η k R hR heq hs H0 := by
  unfold Data
  dsimp only
  intro r hr hrε
  obtain ⟨h,hinj,hmap,hrange,hline⟩ := SameWitnessHopfConsumer.export_extension
    G f1 p u η R hR heq hs H0.choose hf hReq eK hweight r hr hrε
  unfold RetainedHopfLine.Witness at hline
  dsimp only at hline
  obtain ⟨eQ,hrep,eB,hVB,hrank,hFiber,⟨eL,heL⟩,hbase⟩ := hline
  let native := H0.choose_spec.choose_spec.choose_spec r hr hrε
  let cs := native.choose_spec.2.2.2.2.choose
  let := cs
  have hboundary := native.choose_spec.2.2.2.2.choose_spec.choose_spec.2.2.2.2.1
  exact ⟨cs,rfl,h,hinj,hmap,hrange,eQ,hrep,eB.trans (Homeomorph.setCongr hboundary.symm),
    hVB,hrank,hFiber,⟨eL,heL⟩,hbase⟩

end IndexTheory.Index.ActualOriginalHopfData
#lint- only unusedArguments simpNF synTaut
