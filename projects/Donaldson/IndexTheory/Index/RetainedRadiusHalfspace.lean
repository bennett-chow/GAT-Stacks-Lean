import IndexTheory.Index.EquivariantRadiusPhaseChart
import IndexTheory.Index.PhysicalSliceQuotientAtlas
import IndexTheory.Index.ParameterQuotientChart
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedRadiusHalfspace
open Set Topology
open EquivariantRadiusPhaseChart EquivariantRadialRegularity
open PhysicalPhaseTrivialization SplitSubmersionLevelSet RegularPhaseSlice
open scoped ContDiff

variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The literal inherited closed halfspace of the genuine triple derivative kernel. -/
abbrev Halfspace (D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)) :=
  {p : D.ker × ℝ // 0 ≤ p.2}

/-- The actual relatively open parameter domain in that same halfspace. -/
def parameterDomain {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) : Set (Halfspace D) :=
  {p | (p.val.1,((0,0),p.val.2)) ∈ e.target}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem isOpen_parameterDomain {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) :
    IsOpen (parameterDomain e) := isOpen_radiusHalfspaceDomain e

/-- Reassociate only the defining subtypes; no topology or norm is replaced. -/
def domainHomeomorph {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) :
    {p : D.ker × ℝ // (p.1,((0,0),p.2)) ∈ e.target ∧ 0 ≤ p.2} ≃ₜ parameterDomain e where
  toFun p := ⟨⟨p.val,p.property.2⟩,p.property.1⟩
  invFun p := ⟨p.val.val,p.property,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Exact local retained-set membership joins the actual radius chart to the
positive slice of that SAME set. This premise is discharged by the exterior
membership theorem; no invariant chart or quotient topology is assumed. -/
def sliceRestriction {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (S : Set (A × E))
    (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
    (hlocal : ∀ x ∈ e.source, x ∈ S ↔ f x=0 ∧ c ≤ radiusSq P x) :
    {x : A × E // x ∈ e.source ∧ f x=0 ∧ phaseFunctional ℓ x=0 ∧ c ≤ radiusSq P x} ≃ₜ
      {x : PositiveSlice S (0:E) ℓ // x.val.val ∈ e.source} where
  toFun x := ⟨⟨⟨x.val,(hlocal x.val x.property.1).mpr ⟨x.property.2.1,x.property.2.2.2⟩⟩,
    by simpa only [zero_add,CirclePhaseSlice.sliceSet,mem_ofPred_eq,phaseFunctional_apply] using
      And.intro x.property.2.2.1 (hpos x.val x.property.1)⟩,x.property.1⟩
  invFun x := ⟨x.val.val.val,x.property,(hlocal x.val.val.val x.property).mp x.val.val.property |>.1,
    by simpa only [zero_add,CirclePhaseSlice.sliceSet,mem_ofPred_eq,phaseFunctional_apply] using x.val.property.1,
    (hlocal x.val.val.val x.property).mp x.val.val.property |>.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The genuine radius halfspace parameters openly parametrize the retained
positive slice in its original relative topology. -/
def parameterSlice {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B=ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P c))
    (S : Set (A × E))
    (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
    (hlocal : ∀ x ∈ e.source, x ∈ S ↔ f x=0 ∧ c ≤ radiusSq P x) :
    parameterDomain e → PositiveSlice S (0:E) ℓ :=
  Subtype.val ∘ sliceRestriction e f ℓ P c S hpos hlocal ∘
    (radiusHalfspaceHomeomorph e he).symm ∘ (domainHomeomorph e).symm

@[simp] theorem parameterSlice_val {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B=ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P c))
    (S : Set (A × E))
    (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
    (hlocal : ∀ x ∈ e.source, x ∈ S ↔ f x=0 ∧ c ≤ radiusSq P x)
    (v : parameterDomain e) :
    (parameterSlice e f ℓ P c he S hpos hlocal v).val.val=radiusParametrization e v.val.val := rfl

theorem parameterSlice_isOpenEmbedding {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B=ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (f : A × E → F) (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (c : ℝ)
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ))=
      coordinateMap D B hB (radiusPhaseEquation f ℓ P c))
    (S : Set (A × E))
    (hpos : ∀ x ∈ e.source, 0 < (ℓ x.2).re)
    (hlocal : ∀ x ∈ e.source, x ∈ S ↔ f x=0 ∧ c ≤ radiusSq P x) :
    IsOpenEmbedding (parameterSlice e f ℓ P c he S hpos hlocal) := by
  have ho : IsOpen {x : PositiveSlice S (0:E) ℓ | x.val.val ∈ e.source} :=
    e.open_source.preimage (by fun_prop)
  exact ho.isOpenEmbedding_subtypeVal.comp
    ((sliceRestriction e f ℓ P c S hpos hlocal).isOpenEmbedding.comp
      ((radiusHalfspaceHomeomorph e he).symm.isOpenEmbedding.comp
        (domainHomeomorph e).symm.isOpenEmbedding))

end IndexTheory.Index.RetainedRadiusHalfspace
#lint- only unusedArguments simpNF synTaut
