import IndexTheory.Index.HopfHyperplane
import IndexTheory.Index.ComplexLocalThomClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePair
import Mathlib.Analysis.Convex.Contractible

/-!
# The actual projective-line hyperplane class by excision

The zero locus of the dual-Hopf coordinate section is the actual point `[1:0]`.
The normal chart `z ↦ [1:z]` transports the original local relative class by
cochain excision. Contractibility of the complementary chart then gives an
absolute degree-two class with an actual cap pairing equal to the zero vertex.
No general first Chern class, analytic orientation calibration, or higher
projective-space recurrence is asserted.
-/

noncomputable section
namespace IndexTheory.Index.HopfProjectiveLineClass

open Set Topology
open IndexTheory.Donaldson.ComplexHopfAtlas
open IndexTheory.Index.HopfHyperplane
open IndexTheory.Index.ComplexLocalThomClass
open DifferentialGeometry.Topology

abbrev ProjectiveLine := Projectivization ℂ (ℂ × ℂ)

def firstCoordinate : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ

def secondCoordinate : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

def infinity : ProjectiveLine := Projectivization.mk ℂ ((1, 0) : ℂ × ℂ) (by simp)

def firstKernelHomeomorph : firstCoordinate.ker ≃ₜ ℂ where
  toFun v := v.val.2
  invFun z := ⟨(0, z), rfl⟩
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext v.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

def secondKernelHomeomorph : secondCoordinate.ker ≃ₜ ℂ where
  toFun v := v.val.1
  invFun z := ⟨(z, 0), rfl⟩
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl v.property.symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

def firstChartHomeomorph : chartDomain firstCoordinate ≃ₜ ℂ :=
  (affineComplementHomeomorph firstCoordinate (1, 0) rfl).trans firstKernelHomeomorph

def secondChartHomeomorph : chartDomain secondCoordinate ≃ₜ ℂ :=
  (affineComplementHomeomorph secondCoordinate (0, 1) rfl).trans secondKernelHomeomorph

def localInclusion (z : ℂ) : ProjectiveLine :=
  Projectivization.mk ℂ ((1, z) : ℂ × ℂ) (by simp)

theorem firstChartHomeomorph_symm_coe (z : ℂ) :
    (firstChartHomeomorph.symm z : ProjectiveLine) = localInclusion z := by
  change Projectivization.mk ℂ (((0, z) : ℂ × ℂ) + (1, 0)) _ = _
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  rfl

theorem secondChartHomeomorph_symm_coe (z : ℂ) :
    (secondChartHomeomorph.symm z : ProjectiveLine) =
      Projectivization.mk ℂ ((z, 1) : ℂ × ℂ) (by simp) := by
  change Projectivization.mk ℂ (((z, 0) : ℂ × ℂ) + (0, 1)) _ = _
  simp only [Prod.mk_add_mk, zero_add, add_zero]

/-- The first affine chart is an actual open embedding of the complex plane. -/
theorem isOpenEmbedding_localInclusion : IsOpenEmbedding localInclusion := by
  have h : localInclusion = (Subtype.val : chartDomain firstCoordinate → ProjectiveLine) ∘
      firstChartHomeomorph.symm := funext fun z => (firstChartHomeomorph_symm_coe z).symm
  rw [h]
  exact (isOpen_chartDomain firstCoordinate).isOpenEmbedding_subtypeVal.comp
    firstChartHomeomorph.symm.isOpenEmbedding

@[fun_prop] theorem continuous_localInclusion : Continuous localInclusion :=
  isOpenEmbedding_localInclusion.continuous

theorem localInclusion_range : range localInclusion = chartDomain firstCoordinate := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rw [← firstChartHomeomorph_symm_coe]
    exact (firstChartHomeomorph.symm z).property
  · intro hp
    refine ⟨firstChartHomeomorph ⟨p, hp⟩, ?_⟩
    rw [← firstChartHomeomorph_symm_coe, Homeomorph.symm_apply_apply]

@[simp] theorem localInclusion_zero : localInclusion 0 = infinity := rfl

theorem localInclusion_image_zero : localInclusion '' ({0} : Set ℂ) = {infinity} := by
  rw [image_singleton, localInclusion_zero]

theorem localInclusion_preimage_infinity : localInclusion ⁻¹' ({infinity} : Set ProjectiveLine) = {0} := by
  ext z
  change localInclusion z = infinity ↔ z = 0
  rw [← localInclusion_zero]
  exact isOpenEmbedding_localInclusion.injective.eq_iff

theorem localInclusion_preimage_secondChart :
    localInclusion ⁻¹' chartDomain secondCoordinate = ({0}ᶜ : Set ℂ) := by
  ext z
  change localInclusion z ∈ chartDomain secondCoordinate ↔ z ≠ 0
  rw [localInclusion, mk_mem_chartDomain]
  rfl

theorem localInclusion_mapsTo_punctured :
    MapsTo localInclusion ({0}ᶜ : Set ℂ) (chartDomain secondCoordinate) := by
  intro z hz
  change z ∈ localInclusion ⁻¹' chartDomain secondCoordinate
  rw [localInclusion_preimage_secondChart]
  exact hz

theorem infinity_not_mem_secondChart : infinity ∉ chartDomain secondCoordinate := by
  rw [infinity, mk_mem_chartDomain]
  simp [secondCoordinate]

theorem not_mem_secondChart_iff (p : ProjectiveLine) :
    p ∉ chartDomain secondCoordinate ↔ p = infinity := by
  constructor
  · induction p using Projectivization.ind with
    | h v hv =>
      intro hp
      rw [mk_mem_chartDomain] at hp
      have hv2 : v.2 = 0 := not_not.mp hp
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨v.1, ?_⟩
      apply Prod.ext
      · simp
      · simpa using hv2.symm
  · rintro rfl
    exact infinity_not_mem_secondChart

theorem secondChart_eq_compl_infinity :
    chartDomain secondCoordinate = ({infinity}ᶜ : Set ProjectiveLine) := by
  ext p
  simpa only [not_not, mem_compl_iff, mem_singleton_iff] using
    not_congr (not_mem_secondChart_iff p)

theorem secondSection_zero_iff (p : ProjectiveLine) :
    dualHopfSection secondCoordinate p = 0 ↔ p = infinity := by
  have h : dualHopfSection secondCoordinate p = 0 ↔ p ∉ chartDomain secondCoordinate := by
    simpa only [not_not] using not_congr (dualHopfSection_ne_zero_iff secondCoordinate p)
  exact h.trans (not_mem_secondChart_iff p)

theorem secondSection_zeroLocus :
    {p : ProjectiveLine | dualHopfSection secondCoordinate p = 0} = {infinity} := by
  ext p
  exact secondSection_zero_iff p


theorem infinity_mem_firstChart : infinity ∈ chartDomain firstCoordinate := by
  rw [infinity, mk_mem_chartDomain]
  simp [firstCoordinate]

theorem chart_cover : chartDomain firstCoordinate ∪ chartDomain secondCoordinate =
    (univ : Set ProjectiveLine) := by
  apply eq_univ_of_forall
  intro p
  by_cases hp : p ∈ chartDomain secondCoordinate
  · exact Or.inr hp
  · rw [not_mem_secondChart_iff] at hp
    exact Or.inl (hp ▸ infinity_mem_firstChart)

/-- The complement of the hyperplane point has its actual affine-plane topology. -/
def complementHomeomorph : ({infinity}ᶜ : Set ProjectiveLine) ≃ₜ ℂ :=
  (Homeomorph.setCongr secondChart_eq_compl_infinity.symm).trans secondChartHomeomorph

theorem complementHomeomorph_symm_coe (z : ℂ) :
    (complementHomeomorph.symm z : ProjectiveLine) =
      Projectivization.mk ℂ ((z, 1) : ℂ × ℂ) (by simp) :=
  secondChartHomeomorph_symm_coe z


/-- The hyperplane complement on the original projective-line carrier. -/
abbrev hyperplaneComplement : Set ProjectiveLine := {infinity}ᶜ

theorem isClosed_infinity : IsClosed ({infinity} : Set ProjectiveLine) := by
  simpa only [secondChart_eq_compl_infinity, compl_compl] using
    (isOpen_chartDomain secondCoordinate).isClosed_compl

instance complementContractible : ContractibleSpace hyperplaneComplement :=
  complementHomeomorph.contractibleSpace

/-- The actual open chart as the continuous map used by original singular chains. -/
def localChart : C(ℂ, ProjectiveLine) := ⟨localInclusion, continuous_localInclusion⟩

theorem localChart_mapsTo_punctured : MapsTo localChart puncturedPlane hyperplaneComplement := by
  change MapsTo localChart ({0}ᶜ : Set ℂ) ({infinity}ᶜ : Set ProjectiveLine)
  rw [← secondChart_eq_compl_infinity]
  exact localInclusion_mapsTo_punctured

/-- Excision on the original relative cohomology, using the actual normal chart. -/
def localExcisionEquiv : integralRelativeCohomology 2 hyperplaneComplement ≃ₗ[ℤ]
    integralRelativeCohomology 2 puncturedPlane :=
  LinearEquiv.ofBijective (integralRelativeCohomologyMap 2 localChart localChart_mapsTo_punctured)
    (by
      have himage : localChart '' ({0} : Set ℂ) = {infinity} := localInclusion_image_zero
      have hc : IsClosed (localChart '' ({0} : Set ℂ)) := by
        rw [himage]
        exact isClosed_infinity
      have h := integralRelativeCohomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
        2 localChart isOpenEmbedding_localInclusion {0} hc
      have H : ∀ hmap : MapsTo localChart ({0}ᶜ : Set ℂ) (localChart '' ({0} : Set ℂ))ᶜ,
          Function.Bijective (integralRelativeCohomologyMap 2 localChart hmap) := fun _ => h
      rw [himage] at H
      exact H localChart_mapsTo_punctured)

@[simp] theorem localExcisionEquiv_apply (a : integralRelativeCohomology 2 hyperplaneComplement) :
    localExcisionEquiv a =
      integralRelativeCohomologyMap 2 localChart localChart_mapsTo_punctured a := rfl

/-- The actual relative class supported at the dual-Hopf hyperplane point. -/
def relativeHyperplaneClass : integralRelativeCohomology 2 hyperplaneComplement :=
  localExcisionEquiv.symm normalizedClass

theorem relativeHyperplaneClass_pullback :
    integralRelativeCohomologyMap 2 localChart localChart_mapsTo_punctured
      relativeHyperplaneClass = normalizedClass :=
  localExcisionEquiv.apply_symm_apply normalizedClass

/-- The chosen original local generator transported by the actual chart pair map. -/
def relativeHyperplaneGenerator : integralRelativeHomology 2 hyperplaneComplement :=
  integralRelativeHomologyMap 2 localChart localChart_mapsTo_punctured localGenerator

/-- The relative cap is the actual singular vertex class of the hyperplane point. -/
theorem relativeHyperplaneClass_cap :
    integralRelativeCohomologyCapToAbsolute hyperplaneComplement 2 0
      relativeHyperplaneClass relativeHyperplaneGenerator =
      integralZeroChainClass (integralVertexChain infinity) := by
  have h := integralRelativeCohomologyCapToAbsolute_natural 2 0 localChart
    localChart_mapsTo_punctured relativeHyperplaneClass localGenerator
  rw [relativeHyperplaneClass_pullback, cap_normalizedClass_eq_vertex,
    integralZeroChainClass_map, integralVertexChain_map] at h
  exact h.symm

/-- Contractibility of the actual affine complement identifies relative and absolute classes. -/
def relativeToAbsoluteEquiv : integralRelativeCohomology 2 hyperplaneComplement ≃ₗ[ℤ]
    integralSingularCohomology 2 ProjectiveLine :=
  LinearEquiv.ofBijective (integralRelativeToAbsoluteCohomology 2 hyperplaneComplement)
    (integralRelativeToAbsoluteCohomology_bijective_of_contractibleSpace 1 _)

/-- The actual absolute class supplied by the relative hyperplane construction. -/
def hyperplaneClass : integralSingularCohomology 2 ProjectiveLine :=
  integralRelativeToAbsoluteCohomology 2 hyperplaneComplement relativeHyperplaneClass

/-- Original projective-line degree-two cohomology, normalized by the actual hyperplane class. -/
def projectiveLineClassEquiv : integralSingularCohomology 2 ProjectiveLine ≃ₗ[ℤ] ℤ :=
  relativeToAbsoluteEquiv.symm.trans (localExcisionEquiv.trans localClassEquiv)

theorem projectiveLineClassEquiv_hyperplaneClass : projectiveLineClassEquiv hyperplaneClass = 1 := by
  change localClassEquiv (localExcisionEquiv
    (relativeToAbsoluteEquiv.symm (relativeToAbsoluteEquiv relativeHyperplaneClass))) = 1
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg localClassEquiv relativeHyperplaneClass_pullback |>.trans
    localClassEquiv_normalizedClass

/-- An actual absolute homology class lifting the specified local generator. -/
def projectiveLineHomologyClass : integralSingularHomology 2 ProjectiveLine :=
  (integralAbsoluteToRelativeIsoOfContractible 0 hyperplaneComplement).toLinearEquiv.symm
    relativeHyperplaneGenerator

theorem projectiveLineHomologyClass_restriction :
    integralAbsoluteToRelative 2 hyperplaneComplement projectiveLineHomologyClass =
      relativeHyperplaneGenerator :=
  (integralAbsoluteToRelativeIsoOfContractible 0 hyperplaneComplement).toLinearEquiv.apply_symm_apply _

/-- The actual absolute cap pairing has unit normalization at the hyperplane vertex. -/
theorem hyperplaneClass_cap :
    integralSingularCohomologyCapProduct 2 0 hyperplaneClass projectiveLineHomologyClass =
      integralZeroChainClass (integralVertexChain infinity) := by
  change integralSingularCohomologyCapProduct 2 0
    (integralRelativeToAbsoluteCohomology 2 hyperplaneComplement relativeHyperplaneClass)
      projectiveLineHomologyClass = _
  rw [← integralRelativeCohomologyCapToAbsolute_absoluteToRelative,
    projectiveLineHomologyClass_restriction]
  exact relativeHyperplaneClass_cap

/-- The unit evaluation is an equality for the actual original cap and augmentation maps. -/
theorem hyperplaneClass_cap_augmentation :
    integralZeroAugmentation
      (integralSingularCohomologyCapProduct 2 0 hyperplaneClass projectiveLineHomologyClass) = 1 := by
  rw [hyperplaneClass_cap]
  exact integralZeroAugmentation_vertex infinity

theorem hyperplaneClass_ne_zero : hyperplaneClass ≠ 0 := by
  intro hz
  have h := projectiveLineClassEquiv_hyperplaneClass
  rw [hz, map_zero] at h
  exact zero_ne_one h

theorem projectiveLineClassEquiv_smul_hyperplaneClass
    (a : integralSingularCohomology 2 ProjectiveLine) :
    projectiveLineClassEquiv a • hyperplaneClass = a := by
  apply projectiveLineClassEquiv.injective
  rw [map_zsmul, projectiveLineClassEquiv_hyperplaneClass]
  simp

end IndexTheory.Index.HopfProjectiveLineClass
