import IndexTheory.Index.RadiusBoundaryChartData
import IndexTheory.Index.HalfspaceTransition
import IndexTheory.Index.QuotientPhaseRegion

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedBoundaryCompatibility
open Set Topology
open scoped ContDiff
open RadiusBoundaryChartData RetainedRadiusHalfspace EquivariantRadiusPhaseChart
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : A × E → F} {ℓ m : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D₁ D₂ : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}

/-- Actual ambient radius-phase overlap, retaining the signed radius and the
literal inherited kernels supplied by the two local chart producers. -/
def ambientTransition (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖) :
    OpenPartialHomeomorph (D₁.ker × ℝ) (D₂.ker × ℝ) :=
  RadiusPhaseTransition.radiusTransition f P c ℓ m C.chart D.chart C.chart_eq D.chart_eq hf hP
    (fun x hx => by simpa only [mem_ofPred_eq,zero_add] using C.source_positive x hx)
    (fun x hx => by simpa only [mem_ofPred_eq,zero_add] using D.source_positive x hx)
    C.inverse_smooth D.inverse_smooth

/-- Its exact closed-halfspace restriction is a local homeomorphism in the
original relative topologies, before any boundary manifold is declared. -/
def halfspaceTransition (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖) :
    OpenPartialHomeomorph (Halfspace D₁) (Halfspace D₂) :=
  HalfspaceTransition.restrict (ambientTransition C D hf hP) (fun _ => rfl) (fun _ => rfl)

/-- The complete original quotient-chart overlap equals the analytic normalized
halfspace overlap; it is not merely a smaller sufficient domain. -/
theorem exact_overlap (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₁))
    (qD : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₂))
    (hC : C.Spec act qC) (hD : D.Spec act qD) :
    (qC.symm.trans qD).source=Subtype.val ⁻¹' RadiusPhaseTransition.overlap m C.chart D.chart := by
  ext p
  change (p ∈ qC.target ∧ qC.symm p ∈ qD.source) ↔ _
  rw [hC.2.1]
  constructor
  · rintro ⟨hp,hq⟩
    rw [hC.2.2.2 ⟨p,hp⟩,hD.1] at hq
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S D.chart.source (0:E) m
      hS act ha (C.representative ⟨p,hp⟩)).mp (by simpa only [zero_add] using hq)
    rw [C.representative_val] at h
    exact ⟨hp,h.1,h.2⟩
  · intro hp
    refine ⟨hp.1,?_⟩
    rw [hC.2.2.2 ⟨p,hp.1⟩,hD.1]
    have h := (QuotientPhaseRegion.quotient_mem_positive_region_iff S D.chart.source (0:E) m
      hS act ha (C.representative ⟨p,hp.1⟩)).mpr (by
        rw [C.representative_val]
        exact ⟨hp.2.1,hp.2.2⟩)
    simpa only [zero_add] using h

/-- The two actual inverse-chart representatives determine the same original
orbit point, using the explicit physical normalization circle element. -/
theorem representative_same_orbit (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (p : Halfspace D₁) (hp : p ∈ (halfspaceTransition C D hf hP).source) :
    let t := halfspaceTransition C D hf hP
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (D.representative ⟨t p,(t.map_source hp).1⟩)=
    @Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (C.representative ⟨p,hp.1⟩) := by
  dsimp only
  let := act
  apply Quotient.sound
  refine ⟨(CirclePhaseSlice.phase ⟨m ((0:E)+(radiusParametrization C.chart p.val).2),hp.2.1⟩)⁻¹,?_⟩
  apply Subtype.ext
  apply (ha _ _).trans
  rw [C.representative_val,D.representative_val]
  have h := RadiusPhaseTransition.parametrization_transition f P c ℓ m C.chart D.chart
    C.chart_eq D.chart_eq hf hP hp
  exact (PhysicalPhaseTransition.normalize_eq_shift (0:E) m
    (x:=radiusParametrization C.chart p.val) hp.2.1).symm.trans h.symm

/-- The original quotient coordinate change is exactly the constructed
halfspace transition on the whole actual overlap. -/
theorem exact_transition (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₁))
    (qD : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₂))
    (hC : C.Spec act qC) (hD : D.Spec act qD)
    {p : Halfspace D₁} (hp : p ∈ (qC.symm.trans qD).source) :
    (qC.symm.trans qD) p=halfspaceTransition C D hf hP p := by
  have ho : p ∈ (halfspaceTransition C D hf hP).source := by
    rw [exact_overlap C D hS act ha qC qD hC hD] at hp
    exact hp
  let t := halfspaceTransition C D hf hP
  let v : D.parameterDomain := ⟨t p,(t.map_source ho).1⟩
  have hq := representative_same_orbit C D hf hP act ha p ho
  change qD (qC.symm p)=v.val
  calc
    qD (qC.symm p)=qD (@Quotient.mk S (@MulAction.orbitRel Circle S _ act)
      (C.representative ⟨p,ho.1⟩)) := congrArg qD (hC.2.2.2 ⟨p,ho.1⟩)
    _=qD (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) (D.representative v)) :=
      congrArg qD hq.symm
    _=v.val := hD.2.2.1 v

/-- Both directions of the complete actual quotient overlap extend to smooth
ambient maps that preserve signed radius exactly. -/
theorem smooth_ambient_extension (C : Data f ℓ P c S D₁) (D : Data f m P c S D₂)
    (hf : ∀ (z : Circle) x, f (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔ f x=0)
    (hP : ∀ (z : Circle) x, ‖P (UniversalCircle4.shiftCircle (0:E) z x)‖=‖P x‖)
    (hS : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (act : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S act.toSMul z x).val=UniversalCircle4.shiftCircle (0:E) z x.val)
    (qC : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₁))
    (qD : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act) (Halfspace D₂))
    (hC : C.Spec act qC) (hD : D.Spec act qD) :
    let t := ambientTransition C D hf hP
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (qC.symm.trans qD).source=Subtype.val ⁻¹' t.source ∧
      (∀ p ∈ (qC.symm.trans qD).source, ((qC.symm.trans qD) p).val=t p.val) ∧
      (∀ q ∈ (qD.symm.trans qC).source, ((qD.symm.trans qC) q).val=t.symm q.val) ∧
      (∀ p, (t p).2=p.2) ∧ (∀ q, (t.symm q).2=q.2) := by
  refine ⟨RadiusPhaseTransition.contDiffOn_transition m D₂ D.rightInverse D.comp_rightInverse
    C.chart D.chart C.inverse_smooth,
    RadiusPhaseTransition.contDiffOn_transition ℓ D₁ C.rightInverse C.comp_rightInverse
    D.chart C.chart D.inverse_smooth,
    exact_overlap C D hS act ha qC qD hC hD,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro p hp
    rw [exact_transition C D hf hP hS act ha qC qD hC hD hp]
    rfl
  · intro q hq
    rw [exact_transition D C hf hP hS act ha qD qC hD hC hq]
    rfl

end IndexTheory.Index.RetainedBoundaryCompatibility
#lint- only unusedArguments simpNF synTaut
