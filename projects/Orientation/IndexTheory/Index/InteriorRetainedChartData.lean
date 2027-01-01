import IndexTheory.Index.MixedRadiusPhaseTransition
import IndexTheory.Index.PhysicalSliceQuotientAtlas
import IndexTheory.Index.ParameterQuotientChart

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InteriorRetainedChartData
open Set Topology
open scoped ContDiff
open SplitSubmersionLevelSet MixedRadiusPhaseTransition PhysicalPhaseTrivialization RegularPhaseSlice
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual interior equation-and-phase chart in the original retained set.
The exact local membership condition expresses that this chart lies in its
interior; it does not assume a quotient topology or smooth quotient atlas. -/
structure Data (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (S : Set (A × E)) (J : (A × E) →L[ℝ] (F × ℝ)) where
  rightInverse : (F × ℝ) →L[ℝ] A × E
  comp_rightInverse : J.comp rightInverse=ContinuousLinearMap.id ℝ _
  chart : OpenPartialHomeomorph (A × E) (J.ker × (F × ℝ))
  chart_eq : (chart : (A × E) → J.ker × (F × ℝ))=
    coordinateMap J rightInverse comp_rightInverse (interiorEquation f ℓ)
  source_positive : ∀ x ∈ chart.source, 0<(ℓ x.2).re
  local_member : ∀ x ∈ chart.source, x ∈ S ↔ f x=0
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target

variable {f : A × E → F} {ℓ : E →L[ℂ] ℂ} {S : Set (A × E)}
  {J : (A × E) →L[ℝ] (F × ℝ)}

def Data.parameterDomain (C : Data f ℓ S J) : Set J.ker :=
  SplitSubmersionLevelSet.parameterDomain C.chart (0,0)

/-- Reassociation of actual level and positive-slice subtypes only. -/
def Data.levelSlice (C : Data f ℓ S J) :
    {x : A × E // x ∈ C.chart.source ∧ interiorEquation f ℓ x=(0,0)} ≃ₜ
    {x : PositiveSlice S (0:E) ℓ // x.val.val ∈ C.chart.source} where
  toFun x := ⟨⟨⟨x.val,(C.local_member _ x.property.1).mpr (congrArg Prod.fst x.property.2)⟩,
    ⟨by simpa only [zero_add,interiorEquation,Prod.snd,phaseFunctional_apply] using
      congrArg Prod.snd x.property.2,
      by simpa only [zero_add] using C.source_positive _ x.property.1⟩⟩,x.property.1⟩
  invFun x := ⟨x.val.val.val,x.property,Prod.ext
    ((C.local_member _ x.property).mp x.val.val.property)
    (by simpa only [interiorEquation,Prod.snd,phaseFunctional_apply,zero_add] using x.val.property.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The original inverse chart openly parametrizes the actual retained
positive slice with inherited subspace topologies throughout. -/
def Data.parameterSlice (C : Data f ℓ S J) : C.parameterDomain → PositiveSlice S (0:E) ℓ :=
  Subtype.val ∘ C.levelSlice ∘ (levelSetHomeomorph C.chart C.chart_eq (0,0)).symm

@[simp] theorem Data.parameterSlice_val (C : Data f ℓ S J) (v : C.parameterDomain) :
    (C.parameterSlice v).val.val=parametrization C.chart (0,0) v.val := rfl

theorem Data.parameterSlice_isOpenEmbedding (C : Data f ℓ S J) :
    IsOpenEmbedding C.parameterSlice := by
  have ho : IsOpen {x : PositiveSlice S (0:E) ℓ | x.val.val ∈ C.chart.source} :=
    C.chart.open_source.preimage (by fun_prop)
  exact ho.isOpenEmbedding_subtypeVal.comp
    (C.levelSlice.isOpenEmbedding.comp (levelSetHomeomorph C.chart C.chart_eq (0,0)).symm.isOpenEmbedding)

def Data.representative (C : Data f ℓ S J) (v : C.parameterDomain) : S :=
  (C.parameterSlice v).val

@[simp] theorem Data.representative_val (C : Data f ℓ S J) (v : C.parameterDomain) :
    (C.representative v).val=parametrization C.chart (0,0) v.val := rfl

def Data.pointParameter (C : Data f ℓ S J) (x : S) (hx : x.val ∈ C.chart.source)
    (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) : C.parameterDomain :=
  levelSetHomeomorph C.chart C.chart_eq (0,0)
    (C.levelSlice.symm ⟨⟨x,by simpa only [zero_add] using hphase⟩,hx⟩)

@[simp] theorem Data.representative_pointParameter (C : Data f ℓ S J)
    (x : S) (hx : x.val ∈ C.chart.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    C.representative (C.pointParameter x hx hphase)=x := by
  change (C.levelSlice ((levelSetHomeomorph C.chart C.chart_eq (0,0)).symm
    ((levelSetHomeomorph C.chart C.chart_eq (0,0))
      (C.levelSlice.symm ⟨⟨x,by simpa only [zero_add] using hphase⟩,hx⟩)))).val.val=x
  rw [Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]

/-- Exact source, target and both actual representative formulas. -/
def Data.Spec (C : Data f ℓ S J) (act : MulAction Circle S)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) J.ker) : Prop :=
  q.source=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
    {x : S | x.val ∈ C.chart.source ∧ x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} ∧
  q.target=C.parameterDomain ∧
  (∀ v : C.parameterDomain, q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
    (C.representative v))=v.val) ∧
  (∀ v : C.parameterDomain, q.symm v.val=@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
    (C.representative v))

/-- Construct the quotient chart from the proved open positive-slice embedding,
using the same original action and quotient topology. -/
theorem Data.exists_spec (C : Data f ℓ S J)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S) (hc : @ContinuousSMul Circle S act.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (x : S) (hx : x.val ∈ C.chart.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    ∃ q, C.Spec act q := by
  obtain ⟨j,hj,hrep,_⟩ := PhysicalSliceQuotientAtlas.actual_slice_open_embedding S (0:E) hS act hc ha ℓ
  let k := j ∘ C.parameterSlice
  have hk : IsOpenEmbedding k := hj.comp C.parameterSlice_isOpenEmbedding
  have hkr (v : C.parameterDomain) :
      k v=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) (C.representative v) := hrep _
  have hr : range k=@Quotient.mk S (@MulAction.orbitRel Circle S _ act) ''
      {y : S | y.val ∈ C.chart.source ∧ y.val.2 ∈ CirclePhaseSlice.sliceSet ℓ} := by
    ext q
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨C.representative v,⟨?_,?_⟩,(hkr v).symm⟩
      · exact (C.levelSlice ((levelSetHomeomorph C.chart C.chart_eq (0,0)).symm v)).property
      · simpa only [zero_add,Data.representative] using (C.parameterSlice v).property
    · rintro ⟨y,⟨hy,hph⟩,rfl⟩
      refine ⟨C.pointParameter y hy hph,?_⟩
      rw [hkr,C.representative_pointParameter]
  let : Nonempty C.parameterDomain := ⟨C.pointParameter x hx hphase⟩
  have ho : IsOpen C.parameterDomain := isOpen_parameterDomain C.chart (0,0)
  let q := ParameterQuotientChart.chart ho k hk
  refine ⟨q,(ParameterQuotientChart.chart_source ho k hk).trans hr,
    ParameterQuotientChart.chart_target ho k hk,?_,?_⟩
  · intro v
    rw [← hkr v]
    exact ParameterQuotientChart.chart_apply ho k hk v
  · intro v
    exact (ParameterQuotientChart.chart_symm_apply ho k hk v.val v.property).trans (hkr v)

end IndexTheory.Index.InteriorRetainedChartData
#lint- only unusedArguments simpNF synTaut
