import IndexTheory.Index.InteriorRetainedChartData
import IndexTheory.Index.QuotientPhaseRegion

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InteriorPhaseCompatibility
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet PhysicalPhaseTransition CirclePhaseSlice
open MixedRadiusPhaseTransition InteriorRetainedChartData
variable {A E F : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : A × E → F} {ℓ m : E →L[ℂ] ℂ} {S : Set (A × E)}
  {J L : (A × E) →L[ℝ] (F × ℝ)}

/-- The complete normalized overlap of two actual interior phase charts. -/
def overlap (C : Data f ℓ S J) (D : Data f m S L) : Set J.ker :=
  {v | v ∈ C.parameterDomain ∧ m ((0:E)+(parametrization C.chart (0,0) v).2)≠0 ∧
    normalize (0:E) m (parametrization C.chart (0,0) v) ∈ D.chart.source}

def transition (C : Data f ℓ S J) (D : Data f m S L) : J.ker → L.ker :=
  fun v => kernelProjection L D.rightInverse D.comp_rightInverse
    (normalize (0:E) m (parametrization C.chart (0,0) v))

theorem isOpen_overlap (C : Data f ℓ S J) (D : Data f m S L) : IsOpen (overlap C D) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  have hd := (isOpen_parameterDomain C.chart (0,0)).mem_nhds hv.1
  have hs := ((contDiffOn_parametrization C.chart C.inverse_smooth (0,0)).contDiffAt hd).continuousAt
  have hm : ContinuousAt (fun w => m ((0:E)+(parametrization C.chart (0,0) w).2)) v :=
    m.continuous.continuousAt.comp (continuousAt_const.add hs.snd)
  have hn := (normalize_contDiffAt (0:E) m hv.2.1).continuousAt.comp hs
  exact inter_mem hd (inter_mem (hm.preimage_mem_nhds (isOpen_ne.mem_nhds hv.2.1))
    (hn.preimage_mem_nhds (D.chart.open_source.mem_nhds hv.2.2)))

theorem transition_smooth (C : Data f ℓ S J) (D : Data f m S L) :
    ContDiffOn ℝ ∞ (transition C D) (overlap C D) := by
  intro v hv
  have hs := (contDiffOn_parametrization C.chart C.inverse_smooth (0,0)).contDiffAt
    ((isOpen_parameterDomain C.chart (0,0)).mem_nhds hv.1)
  exact ((kernelProjection L D.rightInverse D.comp_rightInverse).contDiff.contDiffAt.comp v
    ((normalize_contDiffAt (0:E) m hv.2.1).comp v hs)).contDiffWithinAt

variable (C : Data f ℓ S J) (D : Data f m S L)
  (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)

include hf in
theorem normalized_equation {v : J.ker} (hv : v ∈ overlap C D) :
    interiorEquation f m (normalize (0:E) m (parametrization C.chart (0,0) v))=(0,0) := by
  have hlevel := parametrization_equation C.chart C.chart_eq (0,0) hv.1
  have hn := normalize_equation f m hf (parametrization C.chart (0,0) v) hv.2.1 (congrArg Prod.fst hlevel)
  exact Prod.ext hn.1 (by simpa only [interiorEquation,Prod.snd,RegularPhaseSlice.phaseFunctional_apply,zero_add] using hn.2.1)

include hf in
theorem transition_mem_domain {v : J.ker} (hv : v ∈ overlap C D) :
    transition C D v ∈ D.parameterDomain := by
  have h := D.chart.map_source hv.2.2
  rw [D.chart_eq] at h
  change (kernelProjection L D.rightInverse D.comp_rightInverse
    (normalize (0:E) m (parametrization C.chart (0,0) v)),
    interiorEquation f m (normalize (0:E) m (parametrization C.chart (0,0) v))) ∈ D.chart.target at h
  rw [normalized_equation C D hf hv] at h
  exact h

include hf in
theorem representative_identity {v : J.ker} (hv : v ∈ overlap C D) :
    parametrization D.chart (0,0) (transition C D v)=
      normalize (0:E) m (parametrization C.chart (0,0) v) :=
  parametrization_kernelProjection D.chart D.chart_eq hv.2.2 (normalized_equation C D hf hv)

include hf in
theorem normalized_return {v : J.ker} (hv : v ∈ overlap C D) :
    normalize (0:E) ℓ (parametrization D.chart (0,0) (transition C D v))=
      parametrization C.chart (0,0) v := by
  rw [representative_identity C D hf hv,
    normalize_normalize (0:E) ℓ m (x:=parametrization C.chart (0,0) v) hv.2.1]
  exact normalize_eq_self (0:E) ℓ
    (interior_phase f ℓ C.chart C.chart_eq C.source_positive hv.1)

include hf in
theorem transition_inverse {v : J.ker} (hv : v ∈ overlap C D) :
    transition D C (transition C D v)=v := by
  change kernelProjection J C.rightInverse C.comp_rightInverse
    (normalize (0:E) ℓ (parametrization D.chart (0,0) (transition C D v)))=v
  rw [normalized_return C D hf hv]
  exact kernelProjection_parametrization C.chart C.chart_eq (0,0) hv.1

include hf in
theorem transition_mem_overlap {v : J.ker} (hv : v ∈ overlap C D) :
    transition C D v ∈ overlap D C := by
  refine ⟨transition_mem_domain C D hf hv,?_,?_⟩
  · rw [representative_identity C D hf hv]
    exact (functional_normalize_ne_zero_iff (0:E) ℓ m hv.2.1).mpr
      (sliceSet_subset_chartSet ℓ (interior_phase f ℓ C.chart C.chart_eq C.source_positive hv.1))
  · rw [normalized_return C D hf hv]
    exact C.chart.map_target hv.1

/-- Smooth actual different-phase interior coordinates on both full overlaps. -/
def coordinateChange : OpenPartialHomeomorph J.ker L.ker where
  toFun := transition C D
  invFun := transition D C
  source := overlap C D
  target := overlap D C
  map_source' := fun _ hv => transition_mem_overlap C D hf hv
  map_target' := fun _ hv => transition_mem_overlap D C hf hv
  left_inv' := fun _ hv => transition_inverse C D hf hv
  right_inv' := fun _ hv => transition_inverse D C hf hv
  open_source := isOpen_overlap C D
  open_target := isOpen_overlap D C
  continuousOn_toFun := (transition_smooth C D).continuousOn
  continuousOn_invFun := (transition_smooth D C).continuousOn

variable
  (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
  (act : MulAction Circle S)
  (ha : ∀ (z : Circle) (x : S),
    (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
  (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) J.ker)
  (qD : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) L.ker)
  (hC : C.Spec act qC) (hD : D.Spec act qD)

include hS ha hC hD in
theorem exact_overlap : (qC.symm.trans qD).source=overlap C D := by
  ext v
  change (v ∈ qC.target ∧ qC.symm v ∈ qD.source) ↔ _
  rw [hC.2.1]
  constructor
  · rintro ⟨hv,hq⟩
    rw [hC.2.2.2 ⟨v,hv⟩,hD.1] at hq
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S D.chart.source (0:E) m
      hS act ha (C.representative ⟨v,hv⟩)).mp (by simpa only [zero_add] using hq)
    rw [C.representative_val] at h
    exact ⟨hv,h.1,h.2⟩
  · intro hv
    refine ⟨hv.1,?_⟩
    rw [hC.2.2.2 ⟨v,hv.1⟩,hD.1]
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S D.chart.source (0:E) m
      hS act ha (C.representative ⟨v,hv.1⟩)).mpr (by
        rw [C.representative_val]
        exact ⟨hv.2.1,hv.2.2⟩)
    simpa only [zero_add] using h

include hf ha in
theorem representative_same_orbit {v : J.ker} (hv : v ∈ overlap C D) :
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (D.representative ⟨transition C D v,transition_mem_domain C D hf hv⟩)=
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act) (C.representative ⟨v,hv.1⟩) := by
  let := act
  apply Quotient.sound
  refine ⟨(CirclePhaseSlice.phase ⟨m ((0:E)+(parametrization C.chart (0,0) v).2),hv.2.1⟩)⁻¹,?_⟩
  apply Subtype.ext
  apply (ha _ _).trans
  rw [C.representative_val,D.representative_val]
  exact (normalize_eq_shift (0:E) m hv.2.1).symm.trans (representative_identity C D hf hv).symm

include hf hS ha hC hD in
theorem exact_transition {v : J.ker} (hv : v ∈ (qC.symm.trans qD).source) :
    (qC.symm.trans qD) v=transition C D v := by
  have ho : v ∈ overlap C D := by rw [← exact_overlap C D hS act ha qC qD hC hD]; exact hv
  let w : D.parameterDomain := ⟨transition C D v,transition_mem_domain C D hf ho⟩
  change qD (qC.symm v)=w.val
  calc
    qD (qC.symm v)=qD (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (C.representative ⟨v,ho.1⟩)) := congrArg qD (hC.2.2.2 ⟨v,ho.1⟩)
    _=qD (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) (D.representative w)) :=
      congrArg qD (representative_same_orbit C D hf act ha ho).symm
    _=w.val := hD.2.2.1 w

include hf hS ha hC hD in
/-- The actual original quotient transition is smooth on its ENTIRE source. -/
theorem quotient_transition_smooth :
    ContDiffOn ℝ ∞ (qC.symm.trans qD) (qC.symm.trans qD).source := by
  have hs : ContDiffOn ℝ ∞ (transition C D) (qC.symm.trans qD).source := by
    rw [exact_overlap C D hS act ha qC qD hC hD]
    exact transition_smooth C D
  apply hs.congr
  intro v hv
  exact exact_transition C D hf hS act ha qC qD hC hD hv

end IndexTheory.Index.InteriorPhaseCompatibility
#lint- only unusedArguments simpNF synTaut
