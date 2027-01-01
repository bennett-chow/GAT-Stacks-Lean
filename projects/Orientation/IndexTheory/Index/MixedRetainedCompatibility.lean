import IndexTheory.Index.InteriorRetainedChartData
import IndexTheory.Index.RadiusBoundaryChartData
import IndexTheory.Index.QuotientPhaseRegion

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.MixedRetainedCompatibility
open Set Topology
open scoped ContDiff
open RetainedRadiusHalfspace EquivariantRadiusPhaseChart SplitSubmersionLevelSet
open PhysicalPhaseTransition MixedRadiusPhaseTransition
variable {A E F K H : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : A × E → F} {ℓ m : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
  {J : (A × E) →L[ℝ] (F × ℝ)}

/-- The genuine mixed ambient change, using the SAME zero equation and radius. -/
def ambientTransition (C : RadiusBoundaryChartData.Data f m P c S D)
    (I : InteriorRetainedChartData.Data f ℓ S J)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (eK : K ≃ₗᵢ[ℝ] H) : OpenPartialHomeomorph (D.ker × ℝ) J.ker :=
  mixedTransition f P c ℓ m C.chart I.chart C.chart_eq I.chart_eq hf eK
    C.source_positive I.source_positive C.inverse_smooth I.inverse_smooth

variable (C : RadiusBoundaryChartData.Data f m P c S D)
  (I : InteriorRetainedChartData.Data f ℓ S J)
  (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
  (act : MulAction Circle S)
  (ha : ∀ (z : Circle) (x : S),
    (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
  (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D))
  (qI : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) J.ker)
  (hC : C.Spec act qC) (hI : I.Spec act qI)

include hS ha hC hI in
/-- Entire forward quotient overlap, not a selected smaller neighborhood. -/
theorem exact_boundary_overlap :
    (qC.symm.trans qI).source=Subtype.val ⁻¹' boundaryOverlap ℓ C.chart I.chart := by
  ext p
  change (p ∈ qC.target ∧ qC.symm p ∈ qI.source) ↔ _
  rw [hC.2.1]
  constructor
  · rintro ⟨hp,hq⟩
    rw [hC.2.2.2 ⟨p,hp⟩,hI.1] at hq
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S I.chart.source (0:E) ℓ
      hS act ha (C.representative ⟨p,hp⟩)).mp (by simpa only [zero_add] using hq)
    rw [C.representative_val] at h
    exact ⟨hp,h.1,h.2⟩
  · intro hp
    refine ⟨hp.1,?_⟩
    rw [hC.2.2.2 ⟨p,hp.1⟩,hI.1]
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S I.chart.source (0:E) ℓ
      hS act ha (C.representative ⟨p,hp.1⟩)).mpr (by
        rw [C.representative_val]
        exact ⟨hp.2.1,hp.2.2⟩)
    simpa only [zero_add] using h

include hS ha hC hI in
/-- Entire reverse quotient overlap in the original interior kernel. -/
theorem exact_interior_overlap :
    (qI.symm.trans qC).source=interiorOverlap m I.chart C.chart := by
  ext v
  change (v ∈ qI.target ∧ qI.symm v ∈ qC.source) ↔ _
  rw [hI.2.1]
  constructor
  · rintro ⟨hv,hq⟩
    rw [hI.2.2.2 ⟨v,hv⟩,hC.1] at hq
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S C.chart.source (0:E) m
      hS act ha (I.representative ⟨v,hv⟩)).mp (by simpa only [zero_add] using hq)
    rw [I.representative_val] at h
    exact ⟨hv,h.1,h.2⟩
  · intro hv
    refine ⟨hv.1,?_⟩
    rw [hI.2.2.2 ⟨v,hv.1⟩,hC.1]
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S C.chart.source (0:E) m
      hS act ha (I.representative ⟨v,hv.1⟩)).mpr (by
        rw [I.representative_val]
        exact ⟨hv.2.1,hv.2.2⟩)
    simpa only [zero_add] using h

include ha in
/-- Exact original orbit representatives across a mixed chart overlap. -/
theorem representative_same_orbit
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (eK : K ≃ₗᵢ[ℝ] H)
    (p : Halfspace D) (hp : p.val ∈ (ambientTransition C I hf eK).source) :
    let t := ambientTransition C I hf eK
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (I.representative ⟨t p.val,(t.map_source hp).1⟩)=
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (C.representative ⟨p,hp.1⟩) := by
  dsimp only
  let := act
  apply Quotient.sound
  refine ⟨(CirclePhaseSlice.phase ⟨ℓ ((0:E)+(radiusParametrization C.chart p.val).2),hp.2.1⟩)⁻¹,?_⟩
  apply Subtype.ext
  apply (ha _ _).trans
  rw [C.representative_val,I.representative_val]
  have h := interior_representation f P c ℓ m C.chart I.chart C.chart_eq I.chart_eq hf hp
  exact (normalize_eq_shift (0:E) ℓ (x:=radiusParametrization C.chart p.val) hp.2.1).symm.trans h.symm

include hS ha hC hI in
/-- The entire forward quotient transition is exactly the restriction of the
smooth ambient mixed map to the original halfspace. -/
theorem exact_forward
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (eK : K ≃ₗᵢ[ℝ] H)
    {p : Halfspace D} (hp : p ∈ (qC.symm.trans qI).source) :
    (qC.symm.trans qI) p=ambientTransition C I hf eK p.val := by
  have ho : p.val ∈ (ambientTransition C I hf eK).source := by
    rw [exact_boundary_overlap C I hS act ha qC qI hC hI] at hp
    exact hp
  let t := ambientTransition C I hf eK
  let v : I.parameterDomain := ⟨t p.val,(t.map_source ho).1⟩
  have hq := representative_same_orbit C I act ha hf eK p ho
  change qI (qC.symm p)=v.val
  calc
    qI (qC.symm p)=qI (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (C.representative ⟨p,ho.1⟩)) := congrArg qI (hC.2.2.2 ⟨p,ho.1⟩)
    _=qI (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) (I.representative v)) :=
      congrArg qI hq.symm
    _=v.val := hI.2.2.1 v

include hS ha hC hI in
/-- The reverse quotient transition also agrees on its whole original domain;
its halfspace membership comes from the actual quotient chart. -/
theorem exact_reverse
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (eK : K ≃ₗᵢ[ℝ] H)
    {v : J.ker} (hv : v ∈ (qI.symm.trans qC).source) :
    ((qI.symm.trans qC) v).val=(ambientTransition C I hf eK).symm v := by
  let t := ambientTransition C I hf eK
  let p := (qI.symm.trans qC) v
  have hp : p ∈ (qC.symm.trans qI).source := (qI.symm.trans qC).map_source hv
  have ho : p.val ∈ t.source := by
    rw [exact_boundary_overlap C I hS act ha qC qI hC hI] at hp
    exact hp
  have hforward := exact_forward C I hS act ha qC qI hC hI hf eK hp
  have hinv : (qC.symm.trans qI) p=v := (qI.symm.trans qC).left_inv hv
  rw [hinv] at hforward
  exact (t.left_inv ho).symm.trans (congrArg t.symm hforward.symm)

include hS ha hC hI in
/-- Complete two-way quotient compatibility with smooth ambient extensions,
exact domains and both actual orbit coordinate formulas. -/
theorem smooth_ambient_extensions
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (eK : K ≃ₗᵢ[ℝ] H) :
    let t := ambientTransition C I hf eK
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (qC.symm.trans qI).source=Subtype.val ⁻¹' t.source ∧
      (qI.symm.trans qC).source=t.target ∧
      (∀ p ∈ (qC.symm.trans qI).source, (qC.symm.trans qI) p=t p.val) ∧
      ∀ v ∈ (qI.symm.trans qC).source, ((qI.symm.trans qC) v).val=t.symm v := by
  refine ⟨toInterior_smooth ℓ J I.rightInverse I.comp_rightInverse C.chart I.chart C.inverse_smooth,
    toBoundary_smooth m P c eK D C.rightInverse C.comp_rightInverse I.chart C.chart I.inverse_smooth,
    exact_boundary_overlap C I hS act ha qC qI hC hI,
    exact_interior_overlap C I hS act ha qC qI hC hI,?_,?_⟩
  · intro p hp
    exact exact_forward C I hS act ha qC qI hC hI hf eK hp
  · intro v hv
    exact exact_reverse C I hS act ha qC qI hC hI hf eK hv

end IndexTheory.Index.MixedRetainedCompatibility
#lint- only unusedArguments simpNF synTaut
