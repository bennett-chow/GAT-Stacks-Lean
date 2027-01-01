import IndexTheory.Index.RetainedRadiusHalfspace
import IndexTheory.Index.RetainedPhysicalQuotient
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedHalfspaceQuotient
open Set Topology
open RetainedRadiusHalfspace EquivariantRadiusPhaseChart EquivariantRadialRegularity
open PhysicalPhaseTrivialization SplitSubmersionLevelSet RegularPhaseSlice

variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
  {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B=ContinuousLinearMap.id ℝ _}
  (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
  (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
  (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
    coordinateMap D B hB (radiusPhaseEquation f ℓ P c))
  (S : Set (A × E))
  (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
  (hlocal : ∀ x ∈ e.source, x ∈ S ↔ f x=0 ∧ c ≤ radiusSq P x)

/-- The original retained positive representative gives its literal radius
halfspace coordinates through the actual chart. -/
def pointParameter (x : S) (hx : x.val ∈ e.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    RetainedRadiusHalfspace.parameterDomain e :=
  domainHomeomorph e (radiusHalfspaceHomeomorph e he
    ((sliceRestriction e f ℓ P c S hpos hlocal).symm
      ⟨⟨x,by simpa only [zero_add] using hphase⟩,hx⟩))

@[simp] theorem parameterSlice_pointParameter (x : S) (hx : x.val ∈ e.source)
    (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    (parameterSlice e f ℓ P c he S hpos hlocal
      (pointParameter e f ℓ P c he S hpos hlocal x hx hphase)).val=x := by
  simp only [pointParameter,parameterSlice,Function.comp_apply,
    Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]

@[simp] theorem pointParameter_coordinates (x : S) (hx : x.val ∈ e.source)
    (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    (pointParameter e f ℓ P c he S hpos hlocal x hx hphase).val.val=
      (kernelProjection D B hB x.val,radiusSq P x.val-c) := rfl

/-- The actual halfspace parametrization embeds openly into the orbit quotient
of the SAME retained set, with its exact entire local slice image. -/
theorem exists_parameter_quotient_embedding
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S) (hc : @ContinuousSMul Circle S act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val) :
    ∃ j : RetainedRadiusHalfspace.parameterDomain e → UniversalCircleQuotient4.orbitQuotient act,
      IsOpenEmbedding j ∧
      (∀ v, j v=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
        (parameterSlice e f ℓ P c he S hpos hlocal v).val) ∧
      range j=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {x : S | x.val ∈ e.source ∧ x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} := by
  obtain ⟨j,hj,hrep,_⟩ := PhysicalSliceQuotientAtlas.actual_slice_open_embedding S (0:E) hS act hc ha ℓ
  refine ⟨j ∘ parameterSlice e f ℓ P c he S hpos hlocal,
    hj.comp (parameterSlice_isOpenEmbedding e f ℓ P c he S hpos hlocal),
    fun v => hrep _,?_⟩
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨(parameterSlice e f ℓ P c he S hpos hlocal v).val,⟨?_,?_⟩,(hrep _).symm⟩
    · exact (sliceRestriction e f ℓ P c S hpos hlocal
        ((radiusHalfspaceHomeomorph e he).symm ((domainHomeomorph e).symm v))).property
    · simpa only [zero_add] using (parameterSlice e f ℓ P c he S hpos hlocal v).property
  · rintro ⟨x,⟨hx,hphase⟩,rfl⟩
    refine ⟨pointParameter e f ℓ P c he S hpos hlocal x hx hphase,?_⟩
    change j _=Quotient.mk _ x
    rw [hrep,parameterSlice_pointParameter]

/-- A genuine quotient halfspace chart with exact relative source, target,
center and inverse original representatives. No quotient manifold is assumed. -/
theorem exists_quotient_chart
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S) (hc : @ContinuousSMul Circle S act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (x : S) (hx : x.val ∈ e.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    ∃ qchart : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D),
      qchart.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
        {y : S | y.val ∈ e.source ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
      qchart.target=RetainedRadiusHalfspace.parameterDomain e ∧
      @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ qchart.source ∧
      (qchart (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val=
        (kernelProjection D B hB x.val,radiusSq P x.val-c) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain e,
        qchart (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice e f ℓ P c he S hpos hlocal v).val)=v.val) ∧
      (∀ v : RetainedRadiusHalfspace.parameterDomain e,
        qchart.symm v.val=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
          (parameterSlice e f ℓ P c he S hpos hlocal v).val) := by
  obtain ⟨j,hj,hrep,hrange⟩ := exists_parameter_quotient_embedding e f ℓ P c he S hpos hlocal hS act hc ha
  let v0 := pointParameter e f ℓ P c he S hpos hlocal x hx hphase
  let : Nonempty (RetainedRadiusHalfspace.parameterDomain e) := ⟨v0⟩
  let qchart := ParameterQuotientChart.chart (RetainedRadiusHalfspace.isOpen_parameterDomain e) j hj
  have hforward (v : RetainedRadiusHalfspace.parameterDomain e) :
      qchart (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
        (parameterSlice e f ℓ P c he S hpos hlocal v).val)=v.val := by
    rw [← hrep v]
    exact ParameterQuotientChart.chart_apply _ j hj v
  refine ⟨qchart,(ParameterQuotientChart.chart_source _ j hj).trans hrange,
    ParameterQuotientChart.chart_target _ j hj,?_,?_,hforward,?_⟩
  · rw [show qchart.source=range j from ParameterQuotientChart.chart_source _ j hj,hrange]
    exact ⟨x,⟨hx,hphase⟩,rfl⟩
  · have h := hforward v0
    rw [show (parameterSlice e f ℓ P c he S hpos hlocal v0).val=x from
      parameterSlice_pointParameter e f ℓ P c he S hpos hlocal x hx hphase] at h
    exact congrArg Subtype.val h
  · intro v
    exact (ParameterQuotientChart.chart_symm_apply _ j hj v.val v.property).trans (hrep v)

end IndexTheory.Index.RetainedHalfspaceQuotient
#lint- only unusedArguments simpNF synTaut
